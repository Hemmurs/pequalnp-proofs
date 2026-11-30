import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95326__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (22685492238499634320876554168453911903 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (6149515170614345727 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (22348287 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (5407 : ℕ).testBit (tableIndex x)

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega


def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x827000098128240460000000000000000000000000000000000880000000000010800000000000000400000001f03c07400000038000000000000000001b0000000d0000000640001802e0580a800000050000000000000000002600000000024000000000000000880002003c0700d01802c0500901001c0300500800c01001,
0x85d0000000005c00016c2d059000000000000001602b800000158000000001540005400014c290510a013c0004e00013400000000000000000000000004c00012c2504909011c2300008a110218000841040004007e0f81e83c0760001d000000000000390700dc1b0350680cc190310600001782e05a0b0000000560a814828,
0x8001020000000000000000000000000000000000004007f0000003f07d0000003e07b0f41e400078000000000000ee1d8000750e8000000000001cc000000001c80000000000038870000000378000001b80006d0d80000006b0d4000000000d21a0338660ca190000630c41843005f0bc000000000000000000000000000000,
0x8a3000000510001422804f89e0000000009d000270000001362684c89812e2584a800000250498921222404788e00000000000000000000000000000000000000000000000000000000002340008c0000000000000000000000000000458000000000008a00000000000000000000001122200008710c0000008500021041882,
0x8cb00000000000000000000001943246400018e318000000000006280018830c000c200000000000000000000c100000000000000000000000003005f8be17a2f000000176000000001742e45c0b716c2d45a000166000590001622c0578ae0002b4000000002b0000001562a85480000000000000150000538a614a29000000,
0x8e51c838c000001c43840000000000070000000000000000000000000000037c000001bc3746e00000036c6d0d9000000000d81ae3586a8d4000000000000000000000000000000000000000000000000006980000000000000000000000d2000000688d0000000000000000000000019e000670cd0000000000000033000000,
0x90921041c000000004188290420640880800200000000000003fc00000000000000fe0000007e8fc1f63e87c8f80003dc7b0000000007a8001e83cc790f11e03bc000ee1da3b0758000000000000000000000000000000000ea000000000000000000000000000074800000000740e7000000730000000000000000000000000,
0x8000004a894800250000001270000009312500000000000000000001240000000000000048c000002440009092023e47800000000000000000000000000023a000000000004708d91a000000000000004648c00022e00000000000458000000000008a9142264488891000043c0010e000000868000004300000021642800000,
0x80000000000000290000000000000000000000051ca300000000000000000000a28000000000000000000000144286000001422825000000027e4f80000027a0000000000000000000000000000000000009e13b274000001392700000013726c000001350004d0998002644c40013025e4b80012d0004b09580000000000000,
0x968000000b38002cc594b20002c600000000000000001622c2580af8002bc00000000000000ae95c0000000015b00000000000000568ac8002b0000ab80000000000000000558aa95400054c00000000000001522a25400000029e538a694c296000a51490000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000000000000000000000000000002ea5d0000000005cc00000000000001722e200000170000000b78000000000000000000000000000000000000005b80016d00000000000000000000000005b00016b00000000000000000000000000000000000000000000000000b50002d200000000,
0x800330000cb8000000000019600000000000000000000000006540000032800000193324644c818f000638c680031862cc5000000000c4988000000000000000000000030e0000000030c0000000030a6100000000060c00000000000c1000302000001802fe5f800000000000be8002f85ec000002f4000bc9782ee5d800000,
0x8000006dcdb0000006d4da1b3000000d91b1000000d81af0006b8d68003586acd5000000000d49a834e000d3000000694d20000000000000000000000000000000000000000000000000000000000000000001a334400000000000684000000000000000000000000000000680cf800000000cf19d0006700000000066ccd199,
0x800000794000003c8000001e33c4784f000000077cef000000774001dc000000ed800000000ed1d9000000001d83ae758ea9d43a6748e89d039e0000000039c7340000000000000000000000001cc000000e59ca000724e41c738c714e21c3384704e00000006fcdf1bd3786ec000000006e8000000006e400000000000001b8,
0x8000000000000000000000000428001098004248450820f41c8350620b4148240020840e8180000040a81101a02402800ff800000000ff1fd0007f0001fb000000001fa3f27e0fb9f63ea000001f43e67c8f89f03de000f70000007b4f60000007acf51e9000000f41e73cc00000000000000000000000000000000000000000,
0xa3846e8d80000046a000000004688cd190000008c4000000008c11780045c0000022d45800115a2a00000000000000000000000000000000000000000000000001148000000011400044e000000000000000000044c8951200000000000000446001110000000011080044087d0f00043a8710d8000008690ca1842e8590a800,
0x8000000012da5a000964000004b095c0000000095800000000000000000009540025400000129a524a200000250000001278000000012724d00000000000000930000000000012580000092924a480000000024748c00122a4448600000242000001208000000012023f47c0000023d0000000023c4768e80000047200000000,
0x8000009c800000000000000004e2000000000000013826f4dc9b4000000009b000000000000000000009ac00000000000000004d400000000000000000004d200000000000000002684ce000000004cc995322634c4001308000009812fa5e000000000000000000000000000000000000000000004ba000000004b800000000,
0xa9752ca554a293000a4948a9051ea3946a8c516a2944800000a2143a8650a00000284506a09408005009fd3f27d4f80000027b4f49e4000000000000000000000000000000000000004f000000000000000000004ee000000000000013b000000000000000000013a800000000000004e8000000000000000027300000000000,
0xacd598b2d652c9590000000000000000000000000000000000b1d632c5000b11618005840000000000000000000000b05602bf57caf55e2bb574ae55c2b7000000002b60000015a800568acc0000000000000000564ac5582af55cab5562ab554aa5542a754ca955200000000000000546a8950aa053ea794ea9c536a694ca98,
0x80000000000000000ba17380000000000000000000000000000000000000000000000000000002e600000000000000000000000000000000000000000000000000000005cab9171ae25c2b80000005beb796eadc5b6b68000005b2b616bad65aa000002d45a6b4968800000000000005a0b3c0000000000000000000000002ce,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d4ba400000000000000000000000000000000000000,
0x8000000000000000000177aee5dabb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eb000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0xaf84d58a178000760bdd34e285e0001d72f64d18a178000758bd5336285e0001d52f4515eed7780056abcd44fbb5de000d8af2511eed77800146bc53cfbb5de003142f04d988930b1831d895368064f4d30e06274ddc794583a4fce0105e294dfd494606e506ed122f8651a28943e1b4c587531e1f4c988532e2b4ce003ddaef,
0xf8754ec1005aad2f0aacbbaa92eca9cbaab3530ac54b2af529c7945f52518ad579800f0f74181a78c50bc0003c96049df142f0000f1580a76c50bc0003c26009d7142f0000f057fa74c50bc0003be5fc9cf142f0000ef57ea72c50bc0003ba5f89c7142f0000ee57da70c50bc0003b75f49bf142f0000ed57ca6bc50bc0003b2,
0x80734a288d1ad99668e45200313e8bcd4ac534eb0ed994b35ea5cd6a95356a4f8f28bea4a3050a5fba0c0d53b04362bc9d72f6146bc5d52f4f76bbde4b02001e1d54b0546b2c04e0a40066880389f45e6a5621a758469560db32946bd4b9ad52a6ad49f1e517d49460a14bf74181bac5ea28d789b15e4ea97a7bb5def2581000,
0x80b556c1954b0554ec1050a5fba0c0d57a94356a4d58a9635aa578f28b566a60d7a97ea4a30d8af276abe451af1754bd15aaf3792c080078760e01cd38ac34ab68d1ad996e9045200313e8bcd4ac6b66530d7a9735aa54d5a93e3ca2fa928c14297ee830354ec1154b05362bc9d92f8146bc5d52f4f76bbde4b02001e1d55b06,
0xa070da7e6c4933b0449838ae46f629e59a397002e65c246148b3437b0876abe55930bf76bbdd72f60006bd3ab0c016ac5662af596ab5652ab592aa5642a758e6b967ab55e7eed77f8760e0015930b50de1d838004fec2942f8760e000bdb09509e1d838000dec20039a916869d6d9a55b468d6ccb848c2900189f45f6cca6aac,
0x8062f2aecbbab62eaad4b9ab42e2accb7ab2f0ec1cbdb090001c139b0f0041b50c06b40f6389e5892681c5723801732e1233871892fd278a459a1bd843ba5f8ac985fbb5deed57c80035e9e5870020d687036a03b22502c312d0e2b91bf8b196e905c40c998094c522cd0dec21deafd564c2fddaef764be0001af4eec340106b,
0xcb3472e005ccb848c2916686f610ed57cab2617eed77bae5ec000d797162400835a0e0da7c64387c8f81a438ae46f228658a357042fe5d24a148b3437b0876ebe95930bf76bbdd62f50006bcb7b1159dd4d4597957fc7d48a7a0146b56f2756189dd86a7961c9cd878715c829166f8760e9fd852b2617eed778005606bd3e310,
0x91f4824791f91d00092196d6862a00836a170d681a4508190a1e038ae47002e65c24670e3125fa4f148b3437b08774bf15930bf76bbddaaf90006bcbab140041ad0d86d405234434820e81c57237f1632dd20b88193301298a459a1bd843bd5faac985fbb5deec97c00035e5cd898020d6818369f890a1de3f06e0e2b91bd8a7,
0xa2e9742ea57895146bc5dbafa754bd0000a434ac64018a148627d174b81652bc4a0a35e2ed57cbaa5e8000521a363000835a2a0da7b1ca0d76ee26e6626095e8c4522cd0dec21e4b02754bd3ddaef564c2c0057f0e1670d7b173560f151c4704c4e80294355a5055493f54c4f552145502003a934247ec5804a4724291490243,
0x9a906e6a00003a07911aa534363cac41e9c148c0262884348aac121aaf482ab91faad492a0800752630d30a1b1d00c5dc339750cc5cc329710c85bc3197b612001871788f6c70018a14a227d174c018b2bc4b8a35e2ef57ebaa5e8000521a963600c50a4313e8ba5c0b395e25851af176abe5d52f4000290d3b1a0062852409f,
0x80527aba49dae821801085b2121e9f00014448dc788414220c5009f32200a4f57393b5cc000a2246e3c508a013e216c8400005318024c10032f90700a41402104c0600731c00187b1862241d90038274016269b7282aa89faa7aa03f49e832480026259b248a3e9218f928aa0524a82001d491f34669050923037a9ec7c00839,
0xb1e62202108b28000014c40033014786fd191b80000331662202107b27000014c20033014686f5191b60000331262202106b2600a50c311410c04fc2f93d0bc4ec2e800288cb63232500c5d4331730ca5ed848002f05b8b81768f6c908ca4401358cefa435511782ca495048fd8b7534fc0ecd50006849181e037480d689fb23,
0x90d03c4240d10b02c41c0a42533b084cac1d32002194b20226c7085b101eac7c873171fec4c7e31820843d3e54c1e953c7bd531fd5508055821356c8655c21e0038f23f48eca94d1080084354f90b53841d4ca0a0108459420f64e835930074f643d3e2134fa0038f31262cc798880865200002996006602930e5a3237400006,
0xa7f615e1d838000e05e59680421a03c8580e2120348380c8245fd878688f67ac360020d68a64c89165a69a1832b21e9f38fa902ec018bcac072835dbb89b2eac50b9b132e2c48b7b114f8c4158acc95e8c6662600dec20bdb09f0ec1fddaef792c09d52f4000024380a535ecb00210d04a42c1210904641c1100021d0c195804,
0xab2616001873253582919880314290c4fa369702e2598a514ab8da39b68940c9a61c18a210451af176abe5d72f60000f49e9ad66000c4fa4c14290e5f8c29702e1a99ce6987062b04c8a210851af1774bf1daaf90006b45203d282cbc0210d01e42c0710901a41c0600021d04d9700a4fab013dabf4f2af93babd4eaaf139b0f,
0xcb74832cd1ccb146a291989ad660c908c3121f6c3c79d6022d5387c54b1ded84f4b4235690168c640bd11c1393c00a4ed6823f65451540f53517eed779b15e4ed57cbb25f0eb97b3ac5ea0001e942e3c4f8a024766400c50a5613e8ba620cd95e260d5007352c6cd3b1a34ac64d1b1835eb3451af1782bfdd52f4362bcbddaef,
0x8062f2b84baad72e6b58bbad82e2b54b7ad40e000835a234f64bc36a034f24b93992c4ee5013a93fb2a516c3131b2050cbdb090dec200003d696d55ac3166fce353eb3462f674a457e2469f1880715c8ac5667bb5de00052b436c06bd99b17b3a522bf1234f8c4038ae4562b30d70073522d0d38ac356290d28a23462725c246,
0xdbb2bb6d4a9324198c5c5731113cab96e9aa00e6bd99f534fed84f4b593bcd50eb34a3745141bb44360d08d5c640bd1702b45909f13c1dc4a0651241644704e5e59acc44b068c4e4b146a694514b347269c564b74826a45a4b848cac9859b15e4ed57cbb25f0eb97b3ac5eaf057f80007a6b05293d66ccb438ae10000f4bcb35,
0xbbd5fa28d788002f06ad3e09e62cd29aadbb6700149d8452821089e8418a4726281c1286c75a796869a58d8c8b6b7e926dea4497290c5000314ab755795db7457d582ce35a2c1a51ba27e0f0bcb3528aa07a9a8be3ea4c4fa3e62e2b9dbafa76abe451af1764be00003d3569f25b44e66eb39589544facd1c61706fe586e416f,
0xaf9146bc5d92f80000f4d5a7c89ece8a7db329cac16730f132ab96e9ad5c72bd188a4006285205bb670d50eb342357164284470504f802b4b37650c1f14107a4f41d93b0751399bb1715c27d1f17966a51540f53517c7d49baa5e828d78bb25f00001e9ab4f92d99ca5198032050003358b3852add5625795795dea6a2f8fa93,
0x94256227d9e0031429204fa329742fa5889f69c725a29b18a61162402b274014a0b2f27acc051af176ebe9d62f50000f4a20a427c508d6b3b0a04f802c583ac50d8eb552d8d34b1b1916d715295bd4892e5218a000627d1fdbb2bcac1671ad15ed2cdd94107a4f41d93b0745e59a945503d4d45f1f52629520cb6672ef57ebb5,
0x8452821089e8418a4726281c169e5a1a6963b7e926dea4414000c4fb3c560b38d6b3b2860fc9f83c89ece98b0ad14a9065b3392f2cd4a2a81ea6a2f8fa9376ebe9daaf9146bc5d92f80000f4d5a7c67a014a084c27a0c89d82b8ae73a259b68926c5a916a68c55da2153b84936db237b688cddd2fc75cbd9d62f50000f4a213e,
0xd35346cb46a20f67d3352f4bb4902800189f45d2bc4c2134fb0c19590f4f9c7d3d0072fcf25813b75f428d78baa5e800004210148c38019ab67e00c4fa2e14297a578989983518797c65868c0100000a64e9a0eca4438c03a7b860cae09b2e21e9f38fa9314a9298d8bc146bc5d52f4792c09dbafa0006ae5d00841ecf80293b,
0xb090005e196c9868801086a9f216a7084a9a20ea6487a7c001c780420b68601086a9f20ea65050082160748481c41e39d068e68486669419a21e9f109a7d001c780432142000da10052860a89dad088c6ad1fb1628aa07a9a8be3e9e80397e000c381e93c2804f9a134101083475a0b1d40010821241d4d1a000841a3ad058ea,
0xc3065643d3e71f51c5e59af8760e9fd8517b612ac985bac5eaeb97b3c960428d788001486b41e9436a801506b4600c5d56b9735ac5dd6c1715aa5bd6a0700041acfb2792829cc9927b2729dc9c27526f60c945912856249ad8b2745ed8486f610000bc354636d19a734c6f61b13eb4500c5dc491751205cc4797111c5bc4697b,
0x80a8f81b13cab94eeae13aab74e6ad8bb0062eabb8b9aed2e2bb0b7aeb4fad1436a2b6f0555bd15872a5eeda234b6c8e2e8a5f96227c5000369a709a29b113e8da280448900be598a56306318818169e729a39b68380520a0108a412a2503620c0118d19362461086aa0216a7484a9ba4438a8d0deea6a5404adf930d11961a4,
0xaf1764be0000a435a0f4a1c59420d24031755ae5cd6b1715aa5bd6a0700041acfda792829cc992772709d49bd85255644a158926b62c9d17b6121bd840002f0d51a634e6901b1be9764fad209227c015600f7a7b5741a8010713e91f0362795729dd5c27556e9cd5b27f615e1d8386f61000188b440d8de4bbb475741c4fa27a,
0xb1430cc40c089f47d060094140212dc57906008d3ce534d384d2cdd909039148254500891381fc24336c68c9b1831ac58c410d54242d4f5291cf48871d201c14786fa0e010835a3498688cb0d200400000da175352a5e59a8074f684d3ec3065643d3e20b6860256ff1f51cd54ebb200a45ed84ab2616ec17bbac5eaf25810a3,
0xa4355e50569a45561d4d45f1f51c29571d171b549872ab2616ee97e0a35e21bd8400007a5c4a1a7d35a1b108805696018baaee2e6bb4b8aec2debacbdb09001d48bc1432ec9f1a50062eabb8b9aed2e2bb0b7aeb4fad20bbb476f856dbc155b708f2da2340da8ae5a8aa96227dca97b6926e1a29b1ba297e260398900bc50003,
0xb4ba46392908e190c1f404adf00e9ee09b2e21e9f09ead1482ab89fad2486abca0ad348aac3a9a8be3ea3852ae3564c2c37b0876ebe851af176abe40003d2e250d3e9ad0d8845a616bb84939c3a1414000c3500213e93038ad597e3093a9226a673abf1238ac135a134163c6598797d91620209b2e21e9f09ead1482ab89fad2,
0xa7d35a1b44fb5569c7a9bb1500d400ad922f0e2b544f0034ea4fc50a51b2050e600c86a875a2cb49422d323d86414ab8d5930b0dec21d52f4146bc5deafd0000f4b89434fa6b43634d420e0cb486a0056fd2389e0061c56acba17d6289d8a14869d49134e3932e05c57e24714c24b4c63ad09a0b1b324c64c5b0f2f800800005,
0xc1235974452350000014cb00332549872d231c8841a4c583acd55a731a092c7c26c5239315ce734f17cd48614bb48f2f92609e0062852fdbe2d3740bdb82422e511586c69a29571c860fb260470095be01d3df1f51cedd7d3ba5f828d78bc9604ac98580007a5c4a1a7d35ad3cb6b8843d71528590287300642b2616ef57e800,
0x9a35b32cd1c8a46a0aacb72ad2cea9cb35b62b3720b8dbe2d3740bdb7a3f0e3112b82422e5115c7e0dd2183ec90115260471af6246c5793ae5ecac9858002e2020034318246b036b51000014d20032f8cb46a30e1313352ecae45c6a80389e0066a58d9a76346958c9a36302852fbc9604ea97a1b15e428d7880035c02003431,
0xb0b76ebe9daaf9362bc80003d2e250c50b530041ad030713dae00b23772a36f0b15b329cc605ab0f132ab96e9aa00e6a45a1a7158694511a31392e1234b74832cd1ccb146b2bd18c7b0c92143b9af6241bd842b26166c5793b55f2ec97c3ae5eceb17abaa5e8000b89ac0d8295a915655cb75898a435401cd28a2352b70d3adb,
0x8074f60256ff1f51c5e59ac7b0c91f83706f610ac985bae5ecea97a0a35e20001e971286d509dd8b420d38e486a00514c24871418e0cb4b1b178e04b2dbf4932ed245bd4892143bc860fa6a8039a36306bd891a563269d8d1a9636295a906d6a304d9743065643d3e0074f60256f9ad69e9f176753517c7d4717966a1bd842b2,
0x80313e8beda955b66541bc9ee6ee7aa3d8648fa1aa4307d920228d7b12286d50d1b1834ac64d3b1a352c6ca2a81ea6a48d8af2564c2dd62f5754bd1e4b02782bfddbafa76abe451af10000f4b88a44fa1adaa8020e27e8359ea6f4561bb150b6c8ded922f13c00c50b5314ad4836b5135ad3d3e2ec826cba1832bea6a2c87a7c,
0xdb92b6e211037d3fd20038c8d10a28d78bbd5faec17bab2616000b88a40e2d58c78080010740a8032f8014d210864504d9743065641d9024766443d3e0074f6c404eb0e130cb46a31916dc7d499aa00e6b59d93f0ae5042445c3bb148e4b5928cd3c9dd9544962d0838d2e2e0cb4cb04692b9184cd4bd7252bdbf4932e5218a0,
0xb5227ad289858e433619023862d6df8b04bb48f70926dba47f2c91b09e0062852fdbe2d3740bdb82422e511586c0041adaa945503d4d494830e72183ec8b101260471af62450daa1a36306958c9a76346a58d8716ac6c5792b2616edd7d3ba5f8ec97c3ae5ec28d78bc96041bd8400007a5c45227d6ae00c50a5213e8eee216d,
0xc800e2ac9859b15e4ed57cbb25f0ec17bbae5eceb17a80007a5c5acb3b27eba8a2a81ea6a54d6007356cf53eb57352c6cd3b1a34ac64d1b182f2cd4d7b12286d50d8af20000f4b88a46b0c888481120e0620b98583c65004351826cba1832b48ecc887a7c00e9ed890a36362f38fa9335401cd6b3b2821309f83c8ae73a279bb,
0x97a6f6565bb95128aa06e8179b6e55ad994e8f6c73a9a8b65834d898a461e265572dd4f8cf78fa932f2cd657a319668e66626027acd8d6ae30dec215930b792c09d72f6754bd00003d14a6adad15ab705718a8a955cb75be1fc35401cd48b434e2b0d28a23462703635235ab8e5c24696e9065aa3d9668e658a35148d60d7b12,
0x93d66cdec5397600c5d58a1716b25e59a96f6225cd89945503d4d4927c620ac5661ae00e6adad1ad5c668c4e4b146a694514b347269c564b74826a45a4b848c6c5793b55f2ec97c3ae5eceb17afbb5de5ed8480007a29436b5b00a50c1a9410684fc1993b063128dab4725360cfc86c0041ad1559d290d84f48713db19192b94,
0x86a0041b5ad945503d4d4917600c9f1883941ae1c5721756285cd8996f622ac5661ae00e6adad1a916869c561a514468c4e1ad5c7331304b848d2dd20cb34732c51a97966a5c5ac86f6105ed84fbb5de6c5793c9604ed57cbb25f0eb97b3ac5ea0001e8a56b8014a18352820d09f8332760c6251b568e4a589870b067e63f9f8,
0xafd146bc5d72f60dec200003d0d89f4bb9ad69850daf049636d16291c9284015bd1586aa321a78be69a2e09f8332760c6db2389829465da4897290e251b514000da38a613e8d8bcb3528aa07a9a9227acc0a0b2f14ad715930b75cbd9deafd76ebe9daaf9146bc40003d0d89f4d6cb26ba7a6323256c052196091b388aa4c229,
0xb4b3771642844e078295ae0a35e2ef57ebb25f00001e9ad27ed7cb5dc249ce1d0acbf18563c9eb5339d15826b1e32c0100000331749872d211c2841a4c583acd54644c14a22800189f46f6dcac37b3ea1a8010715b09ec93c7f0dec618eb1306c0256f8a56b9d4d490074f7c7d4844b36d60894b4614b2c9aeab2616ee97e3bd,
0xb4468f12017b782aac404edb44672c1192b2616eb17a80007a1b0bb9ab28627db0958b6c8ddbd9f513c00c3500214290c38ad89702e13d9278fe1bda635e6260d8a133b27ed7ec11298966d9a30a5964d7452b5c28aa07a9a92564c2dd72f6146bc437b0876abe40003d0d89f4bb9ad6c000c50a5113e8fa600c896e2bdaa1d6,
0x8b699a97a62a569769225ca43860cae09b2e792c09e0aff76ebe9daaf90002900310e356285b20eda6a68d0833f61e5f00100000a690000a400d0c6091ab658021b18eda6a68d0833f61e5f00100000a691968d499a9785000313ed8404adf14ad7003a7b860cae09b2e21e9f38fa90792c0851af10000f43617735650db11b1,
0xa3fb708ee5a23ab6c8deda2339608c84f003142d90a1b6235401cd6b6021e9f003a7be3ea40d7acd346c60d2b1934ec68d4b1b14ad70a2a81ea6a4837b08564c2ddd2fc764be1d82f775cbd9d62f5146bc4d8af2f76bbc0003d0d89f4bbb650084240a90b0404340c907031070c7c28341078ca0086c6cb46a32519ac6c5e319,
0xa2f2f2cd4b8b598f6d98bdb090dec215930b784c01d92f8758bd5d52f40000f43617613ed9d9216f0c65e59a9716b20001e9768f6d98029410984fc1e13d06515ce744f37712cdb35227ad28983462516390ad86401608fb13b0561a8014493621c4ff4800e4d11a3b862d6df8b037c2b6c505437a2b0de0aab1013b70926dba,
0xb0b774bf0d8af20dec21deafd76ebe9daaf9146bc7ddaef0000f43627d6d4d9087a7c00e9ef8fa93000290509ab6d2018b98862de1f0ba87891888243213908830bcb352e2d64bdb090000f4bb380704e2038b6800c5d4459730e85bc34c9345120d02c7d3e81c00106b3d4e38b9b7e2c0de0aab762a17292d5ba47f6d119db2,
0xa7c142dacb5dc249ce1d0acbf18563c9eb5339d15826b1e32c0100000331749872d211c201d3da106920256ff1f51d160eb31863a5099db55190d345c13f6be6b0039ab6d21a8010716d0e24b6b832d2e04b2dc54a530528dbf4936f5224b94862800189f6ce5ddb2945503d4d491af59a68d8c1a563269d8d1a9636295ae2b2,
0xa1a8ac1364508363c6580200000662e930e5a42385083498b07598c31d6aa321a68b89829465ca43012b7c03a7be3ea38382ba4f40293cab94eaadd39ab64eeae0bb34a284ceca2a8127ed7cbcb35ea6a54d6007356cf4d7acd346c60d2b1934ec68d4b1b14ad71dd2fc564c2ddeafd76abe4d8af2f76bbfc3b074fec280003d,
0xb6b0e0ae93d00a4f2ae53aab74e6ad93bab82ecd28bcb35284ceca2a81ea6a549fb5f35801cd5b3d35eb34d1b1834ac64d3b1a352c6c52b5c564c2ddeafd362bcbddaeff0ec1d3fb0a146bc40003d4f800db6965b7a909c020c9702e242879698c77a9a95564c2ddaaf90006b4a19770e227d8c36c49d2fc615c32d6d4ce7387,
0x8ca6a430a632599849525f24c13c00c50b6b416d0d09a7d00e9ec04adfe3ea38a133b28aa049fb5fea6a54d6007356cf4d7acd346c60d2b1934ec68d4b1b14ad71e130077cbf9dd2fc146bc4d8af2564c2fddaef0000f53e36e2db715283884413006448d10ed50eb321685165a4a111c3480c5f1f51c0256fb186d8278018a1,
0xb1f09a841a4c5739d160eb352184d55a74be498278018a14bf740bdb94457261a232c3485e59a86c6d50c19590f4f9c7d471426764fdaf8a56b851540f535249f1b73ba5f828d78bc9604ac98580007a6b402b6f01083c74a0d1d084472d2f3454accfd2732c010000036dac9c2db230aac7c26c5f3c716ced45739cd6868356,
0xb611ad7452fccd4bc2800189f6e05099d93f6be5e59a8a56b81b1b5145503d4d4927c6dcac985bc960428d7880007a6b5b8965b7a909c02099702e2c4136698c758c98ba42385083498b0759aab4e0d8da80100000adbc04adf00e9ef8fa8e284cec9fb5f14ad70a2a81ea6a493e36e564c2ddaaf90000f4d689f6e065a930e5,
0x9ad6e26a58d9a76346958c9a36306bd668a56b8ee97e3b25f0eb97b3ac5ea28d789b15e5eed77ab26160001eb73457261a23952f6cb1b1dd16a05e59a86c6d49f1b70074f70c195c1365c43d3e71f5266a8039ad6e26bd669a36306958c9a76346a58d8a56b8ac9859b15e5eed7780007a021b93446581864ca2b8c87a1ca97b,
0xa7c00e9ec50b69e3ea4ddd2fc764be1d72f6758bd5d52f4146bc4000a4356dd40210d03642c0990902241c0842333106cc4c1730b054c100021cc4589b1763e025ba00421a06c85813212044838108466620d98982e6160a982010dc98f0c162c2b5890a36202765f24c96c8fa592369608c84f00321e9f050b69e3ea4cd5007,
0xa111b483c6ca0d1b00010920aa2ede4008373ca0e4f303d6e60001d465ad2d81bc1f48f81b43832d000d15bc9796ee02108aa241aa8109a7d416d0c00008e3c83886b760108446d20f1b28346c5162fa0100020b686025ba0032f8c7860b1615ac4851b1013ac384c4be4992d91f4b246d2c1194ae45d04d9709e00684d3e90f,
0xf52686c39be8052860a8a082927e0a09e8272760980014461d11dbe2b148c024a10054864192091648a4491f90f2821449d84e27e11c9e846aae71eb09dcaba74e2c9d28a6718a2a81492a081eb73001d49aa35869c0e5bd8062ee20cba8812e61d0b786991686a41a058fa7d0b8b562f6c24000a463ede5bfb872f01c5bd008,
0xab2617eed77800148020033826f15a18ac6464a0ed4014550292541000ea4d8196b8168084476a0f1d800109534700014a082e27e0b49e82c0005109d142892dfc000052fa00cbe41365c43d3e5176f282da1a134fbc7d3d00001001987b7e01291c792451e290c782411de8fc7754a63d11dbe03b50051540a495040f5b9800,
0x9ac00e6adba9af59a68d8c1a563269d8d1a96361bd842b2616f25813ba5f8ec97c3ac5eaea97a0a35e26c5797bb5de00052007706000019a300a69196b81a68e01b08d699a9785000313e8ba5789a686df587b7e860cad09a7d21e9f38fa7aea6a54d6007356dd4d7acd346c60d2b1934ec68d4b1b792c0851af1754bd0d8af2,
0x88f2e2238b788d9328ac360020d67aa3db842f6c2437b08000dddca1780e05d9c2b242e2190b78630005e0bb47b708c90b88642de18e3d1ea0d400836a2b0e2dea4c3442f2dddca97b70c5adbf1606f0555a209f6ec542e8a5db84936dd23fb688ce58232b648bc4f00314297a660d62eea41b0381e3c9ed961a563c65fa9a95,
0x80870443d3e71f4f401dc1b601aadd8a85b245ede8ac5b646edf8b05ba47ee18b5dc249ae54bddd14ba5e5bbb782ab6d119b4413f2c11909e0062852f1ac00e6adba9af59a68d8c1a563269d8d1a96361bd8427f615e1d839b15e4ac985fbb5deeb17a8a35e2f25813ba5f8ec97c3ae5ecea97a0001493358fb8600c5d448173,
0xb0b792c09dd2fc764be1d62f5754bd051af1362bcbddaef00029266b882936751627c0141b00127b5741ad0a0715c122c412795729dd5c27556e9cd5b27f6141bd8478760e00004b6170ee518f17770edd18b0756241bd8806b9047fe3f1f58f87b8350020da8b2ce1494f80293daba4f2ae53bab84eaadcbb3854e6c3c38b7a,
0xb7f40b234434820e828d78bbd5faec97c2b2616000520712e6e24031751025cc3a16f0d322d0d48340b1f4fa1716ac1c1c297770ec7dc31796eee54bdb862d6df8b03782aad104fb762a17452edc249b6e91fdb44672c1195b245e27801b601aa2852f1ac00e6adba9af59a68d8c1a563269d8d1a9636021c10077065ed84ab2,
0xc99126d4c4217800c5d440b611ad335c41ac00e6adba9af59a68d8c1a563269d8d1a96365c5ab1737125bdc53c960428d78ab2616ee97e17b6126c5797bb5de000521760e3229c58031429244fa33b7c5a6da95570484dbc9f490e1f23e069146bc5dbafa758bd55930b0002903896f71400c50a5213e8fee216db76581c4220,
0xbaa5e8ac985bc9604f057fbbd5faedd7d00035a5d8380a171a018bc87b2ea1e24220c702595a68b8b7a9125ca4314000c4fa4db865adc3a1a914e2cb7b8a2e6e24b8b5635801cd5b7535eb34d1b1834ac64d3b1a352c6cbdb09564c2ddaaf9146bc5dd2fc362bcbddaef000290bb07171897c50003ba05ec4fa4c7288b65f8c2,
0xccd7106b0039ab6ea6bd669a36306958c9a76346a58d83d6e66c5792b2617eed778001480e5c72b148c024a100548a3c5218f04823bd1f8ee2820a49f82827a09c9d826a946a2231a768426a57230b665401b0016eee141cb7b72a5edac8ce6aa321a78beba297e62a569829465da48076a00a2a81492a0ba9a952f2cb41eb73,
0xa3f1dc4ec13448359528d444634ed104fb421352c1194ae45c51540a495040d80083971c0ed4075352a6b0039ab6ea6bd669a36306958c9a76346a58d83d6e6eb17abaa5e86c5792b2617eed7780014827dc7ab148c024a100548a4812191f4824791f91d2821809f85f27a1789d85dad279e329e628aa0524a82ea6a55b08d6,
0xaa8282aaeab106aa8408a2a8106c0041cb8e076a01a68b897290da78be9769205000313ee3ca1b90ea6a54d6007356dd4d7acd346c60d2b1934ec68d4b1b07adccd8af2564c2fddaef76ebe851af176abe4000a4486e4404a4556090d57a4155c8fd56a475629254103d6e6003a9143720ac523009284dfd228f14863c1208ef,
0x80527e1709e85627613a309e48ba76e2c9d1282ab2b211cac045eae11228aa041b001072e381da806aa32260a516b233a62a566ba34a64a5c14000c4fb8f286e43a9a9535801cd5b7535eb34d1b1834ac64d3b1a352c6c1eb73362bc95930bf76bbde2b01146bc5e0aff77abf4000a448ae480293d08c4ec2045338b144df13f,
0x93f54f560851455020d80083971c0ed403511812f5258a000627dc7943721d4d4a9ac00e6adba9af59a68d8c1a563269d8d1a96360f5b99b15e4ac985fbb5deee57d8a35e2000522417286a1a1316a963b81b001072e381da80ea6a54d6007356dd4d7acd346c60d2b1934ec68d4b1b07adccd8af2564c2fddaef0002911fb93,
0xb92492a0ba9a9535801cd5b7535eb34d1b1834ac64d3b1a352c6c38ae02ece540438200ee0c37b08564c2dd62f5362bcbddaef77abf451af176ebe9daaf907adcc000a4276e59c68717186b0039ab6ea6bd669a36306958c9a76346a58d8a000627dc78a35e26c5792b2617eed778001485d9ca84b2740162a9cb27aa94a0aaa,
0xfbb5de000523970041acf706d4231f435c860fede0aadb44692c44fb4535b5347ab1a328c459041f0304180210b03a4340b90902b090ce41c31ec848a31920b574e8d5537d16027450080c38bfc1365c43d3e71f4f40d80083971c0ed4034d1712e521b832d36fd24b55191305288a000627dc7a46012905ca23f72690dc8a45,
0x89f68a6b224b7f276e593e00a4f6ae838ae04f2ae53bab84eaadd39ab62ece54a1b907125b5c0965b8a94adea4414000c4fb8f06c0041cb8e61c5fe09b2e21e9f004382e3e9e803b8328aa041da80ea6a54d6007356dd4d4b1b34ec68d2b19346c60d7acd0dec215930b758bd53fb0af0ec1ddeafd76abe451af107adccd8af2,
0xb9f49eee97e0a472e0025fb9e494edd7d0a472e0025d39d48ced57c8a472e0025c39c482ec97c0a472e0025bb9b47aec17b8a472e0025ab9a472eb97b0a472e00259b9946aeb17a8a472e00258b9800842c0e90d02e4240a907641090ce41c31ec4035b21110c643d47c3e72350ec854101b00106b3dede0aadb4469604924b1,
0xcb77372cdcccb1730000d6ba700a4fc2813b08a5042113d083160e7c52387140de34c16ed385eb5418e51540943721d4d4acc073f2e9cecb8738000d683774c2d25c39c0006a5d28ac96ee6c001a774828a59b99000695d189c962e60001a374496de1300148e5c004c7742955df2fe148e5c004c374094ddeafd148e5c004c0,
0x80862c42dd537641ea840071e010435d497264e33d572dd35401ee517435e311c722770c86263ba1148e5cd6ba7346e88d2ba334ee90d4ba5362bc95930b97ee780058fb2e1b5d40052821309f83c27a0c89d82b8ae732279b98966ce249ae0700041bba6286e40a2a81076a01a98c36962c1a38a668a283a9a9507adce5fb9e,
0xd261ca010001ab15c84004003332c59d520f53c8354ec2503a01d3da134fa82da1cbf73c6b5d39a3744695d19a77486a5d29b15e52ddcd800e3c5dec786b64202085bad00000cc880530307c0c4140200000331b62002083bac00000cc50053070740ac1602200003319010c4884bab00000ccc80530f0940ec1a02600003321,
0x9af6586ad711ad74e68dd11a574669dd21a974a6c5790a472e0003800976001084bab216eb483bac21aea403a7b21e9f00071e632c6cbbd8f0d6c4990b10010ebcfbd82252dec53b463686b803c7e0e15387e1ab1492cdcc9ad74e68dd11a574669dd21a974a6c57900007291cbba7d0d6c4dd721691420dc38c463c658d7007,
0xab84f2ae437b084fec2bc3b070000e5a9b5b48ec658d9770e0ecc64b894366b803c8d10e6ac6332175e6c5791a974a69dd21a574668dd11ad74f301cf800632c6cbbd8f0d6c4b8f008620ec8f858024ade450b4435e6b803c7c0d95307b1ab13d2c5cc1ad74e68dd11a574669dd21a974a6c57900007291cbba7d0d6c45d8807,
0x8ae6262918889e012b8803a7b21e9f26039f96ee6e59b99962e6052397001c798cb1b356ed4b12ae5bb6f4b21aa00ee05069af5c81c1d9c840f4291cbab26166b5d39a3744695d19a77486a5d29b15e40001cb536b691d8cb1b2eeed1d9311762025d831375c1a80106d751658a3d8e27c9f00527b575c7d47a7356c9d55ba77,
0x9c835c01eab9083562ec37b08974e765fb9e148e5fddaef35ae9cd1ba234ae8cd3ba4352e94d8af20000e62935348ec69dbb2d2f001838ae42eac50b9b132e2c48b7b1135c01cd5bb52eeed38fa8f2f6c245239735ae9cd1ba234ae8cd3ba4352e94d8af20000e5a9b5b48ec658dbb600842dd510975641dd610d752c8063317,
0xb1976cc69dba46012d68f0352398915562435569055523f5531782d45609914c244510845000283800250dc82495040ed407534fe5142993f0a04f42786f6112e1ce4bf73c291cbfbb5de6b5d39a3744695d19a77486a5d29b15e40f5b980006c4ea2cbb80041b50c06b41f6389f58b2749f18838217ee1c620715c8ac56634f,
0xa8071e345c00b971632c38ae42eac50b9b132e2c48b7b11562b33a9a8b35c01f8fa7a3562d40398e2821462cbb80dec20bdb0907adce63ba1970e7261ba0148e5fddaef35ae9cd1ba234ae8cd3ba4352e94d8af20000d89d31877200836a180d681ec713eb124d53e3107002e5c38c40e2b9158acc69a6fcd7007aaa410d58b5,
0x9138940c9230092780152291927e166b19e18be780a2a81492a08a1b9021e9f086ba94824412191147ec59a1b7d61edf803a7be3ea43a9a920dec200013a280c643837a7060213e977073575ad3ba00a4fc2c93d0a917cf045b3b0d6ca3b5728965d13d934441b00106b40d2143c97600c0e00097965a9f1881437205154083b,
0xbbd33f4a874004000830040036848459420f64e01d3da134fa82da1800011c7990b1663cc8988bbc207550dfa4401314420a472344f002d623c44fc2c800274500a22482840e52024247cd6da6b268bceec0000534200cccc2a0430940e90a00841dd6109756c683f311762c4dd748641c1a80106d3f360894b46366c9c8db20,
0xbb8630ee437b0807adccbdb09148e5e63ba1980e7e5d39d970e725bb9b986e825fb9e966e67ddaef0000d89d35535eef80000533c00cc542603f0740a90800841dd6311778c8c44b1f10723d10c8b42d648a258e27cd58ecb5239b5788ad5a21a43d3e10d75242dd50074f7c7d48000632e19c50084fa5dc1c86b636c858b245,
0xb2010ed309ab1a0fd24d1348c43762103c8641c1a80106d44f658a3b5a7748fd8b3436fa90c88a41220c3dbf55c3a8435d490f4f801d3d838003c7d48143720925411455020ed4017600dd4d4917965a9f188009658e3c68b88192e085fb80172dfc58b8b196e1c6237b14e1c5721756285cd899716245bd88ab159850428c59,
0x8d1710325c58cb0e2b9158acc35c01cd5bbf630ee4a08518b2ee0d8af2352e94d3ba434ae8cd1ba235ae9fddaef148e5e61ba0980e7e63ba107adcc37b080000d89d3c076ac685df1f5272e9ce8006326addf80420eeb084bab622ec589bae48c02522bbd216ea98b876906806c31316946e62703c27c0149e8588bceed9388c,
0x93f05a50417143721d4d3f94506112015800277c7883246784000029a10066661502184a07485004212ead89bae64e46c03a7b21e9f086ba9e3ea40000390109f4bb86b632c848356248ef040293f0b24f42a45f3c116cec35b28ed5ca259744f64d1106c0041ad0e14372051540838003644a17535240eceaa7c620d55df38f,
0xb1a0fcc603cc7d3e12310dc8641d211030074f61a80171f5201b4f917600d6009297965a9f188009658e3c68b88192e085fb80172de4508715c85d58a1736265c58916f622ac56634435c0e00083b501d4d3f9450611201593a7801bd8417b612291cbcc7743301cfcba73b2e1ce4b1731eed7783d6e60001b1af786c8884ae5,
0x8a1962e60d73c5000de5e62e4148e5cd73c50001c5e5b1435cf1400175794c4cd73c50005cde4b1235cf1400171790c44d73c50005bde3accf76bbcd73c5000ac5e3007362bc8d4ba534ee90d2ba3346e88d6ba7356f10001ae78aefd8c0b5970e70001ab78889a4908cb2c51d9311a6b4786b13c148cf0883bac6221b190087,
0xbd95249f1eb000ea6f6196871796000bcbd76206b9e2ab178c0013e3d67866b9e280006cf5596071796291cb9ae78a00004bd41a331dd09ae78a001c7bd3193301cf9ae78a001c43d217f2e9ce9ae78a001c13d11732e1ce1ae78a001c03d01632ddcd9ae78a001bfbcf1572d5cd1ae78a001bebce14f2cdcc9ae78a001bdbcd,
0xbe40008fdf2b7dea6f6187be3000d0df237e012f5003bde000c3df1ba9012f538fbdd000435f1343012f538fbdd00082df0a7de3ef74002137c09f38fbdd00043defa7be3ef74000077bca40bb3d9001c7deeb90ea6f60001437b8a0ba9bd8000925eda81ea6f60001457b4018bdb092e6f24babca2def1cb8bc82f2f5c00176,
0x800b0afb0fcb7b79a1b1f3800b06facfc37b79a1b1f38008fefa913b8f7a61b1f3800b2efa4f8b797981b1f38008fafa0010717961bd8406b7cc000363e700a4fc2813b08a5042113d083160e7c52387140de354284d389d34c26b6410e58a41f621039437b8515ed0367aa9f1eb3887a4e09e8b807a000035be662dd4dec343,
0xbf5317484708020008400400530e83d4f20d53b068098097a801def20b7c284df03177e7c7dee80063242dfa0762ecf6641bed000c5df992b4f8f5ac2bec000d25f91294f8f5ac1beb000d1df88702ecf663fbea000c4df81474f8f5acbbe9000d6df786c2ecf663ebe8000c45f72026fef3c363e700120df69fd6faf38363e7,
0xbd9632fd4004857ec446ae1d0484025aa1424823e2c821fa9ec7e4688748e42122907642d0aab1c4422385a713aa4062ec52120040024387e00a6058dbac82804083004216fd084bab06cf551fbe5492f6d3e3d6710f48363e7692fc8a1bdc68efc7a9bd82ecf6404bd4e3ef75c13d100ef7988bee21af8887bdf626fc000319,
0xc0100a515ed13d7fa50dee1417fc4fdff80027500191b437c80d9ea83d6e6d6df7a477f8905fd80027effc214507f4000a0bfe083141fd00027aff4823197eb551fc80048eff080d547f200120bfb3780d9eab4c7f0002283fa37a0d9eab4c7f0002aa3f926a9f1eb5887ee001a63f8414e01e806c7cf215fb000b10fdc3c976,
0x5093827a21b1f3d8b80b21e0300080e1f8bb3d96370100048780c4e93e3d669f00c0058b80aeb003bde622fb804bd420d0080031b80870c1b3d58a70040034f806f0923bfce3ef749d40000041a0104527500000453]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 8) (rowVec 5 10) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 18) (rowVec 6 19) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 9) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 4) (rowVec 7 5) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 19) (by decide)
    7 lower_1

def wit7 : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [2, 6], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.or [5, 7], Gate.mk GateOp.and [1, 9], Gate.mk GateOp.or [0, 10], Gate.mk GateOp.or [2, 8], Gate.mk GateOp.and [11, 12], Gate.mk GateOp.not [13]] 14

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit7, by simp [wit7, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95326__k8

theorem PEqualNP.Outside.V_meta_95326__k8 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492238499634320876554168453911903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492238499634320876554168453911903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95326__k8.upper, PEqualNP.Outside.V_meta_95326__k8.lower_0⟩
