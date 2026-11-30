import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95302__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (9758097261944581616668676456271279991 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (528899551606028151 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (117901111 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (1847 : ℕ).testBit (tableIndex x)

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
0x82800009c13025048000000000000000000000008c0000000000011021000000100000000000f80003c0000001d0000000e000036000000000000000000000000000000000068000000320000c00000005c000000000580a81402600000000024000000000000000880002003c0700d01802c0500901001c0300500800c01001,
0x800000144000000a013c2704d09800000000096000000000000000004a000124000000000002400000011c00000000118000000000000000000000000000000000228000880002180000000000042000104000400000001f8000000001f03d0780ec1d0390000e01b83606a0d0198000640c41802f0000b80002d0580ac15029,
0x8000000000000000000000000000000000000000000007a000000000790000000007800000000000000000000000ee1d83a8740e61c8000000e21c03786e0da1b035800000000350690d019c33065000000000640c6188308600be0002f05d0b816c2d0590b015c000560001542a0530a4000000000000000000000000000000,
0x89d0000004e0001362684c898000000000970002580009512824c4909112023c4700011a0004608b1142244408700000000000000000000000000000000010c0000000000000000000000214420831042040000000000000080000000000000000000007f00000000000000000000000fc00000000000000000000001f43e07b,
0x8000002f400000000000000bc00000000000000000000000000005d8001742e45c000000000000000000000000000000000000000000000000002dc5b0b51682cc000b2000000000b100000000000000000000000000005800015e2b8568ac00000000000000000558aa1522a0538a614a29051800144000508a013e27800000,
0x8d50000006a000000000000d300000069000000000688d00000000000000033c00000000000000ce000334660cb194000000c9190000638000000000000000000000000000000000000000000000000000063000000000000000000000000018a310618c218200000000000000000001800000000017e000000000002f800000,
0x8001dc000000000000000000000000000000000000000ed000000000ec1d600000000000000750e90000007400000039c7300000000072800000390718e21c2380000df1bc3746e0000000000000000000000000000000000001b636800000000000000001b20006c000000000000001ae0006b0000000000000000000000000,
0x8000004288480021041c831050000008210300000081101200000000ff1fc0007e8fc1f63e8000001f20007c0f71ec3d4000000000000000000000000000000000000000003d0798000003c80000000000000000000000000000003c400000000000000001e000000000000000000ef000000000000000000000000000000000,
0x8000000000000024047c0000023c4748e00000000000000000000000000000008d800000000000000000000011a000000000000000000000023200000000230000000000000000000000000000000000000001170000000000000000000116000000000000000000000022a45000000226448888000004408790e0004348610b,
0x8000000000000000000000000000000000000000000000026e00000000000000000000000009b135268000001332644c49812f0000009700000000000000000000000000004b400000000000000000000000012c2564a89492824e49892924246000911210000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000005080000000000000000000000000002825009f8000000009f13d2784ec0013a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e400000000000000000000000000000000000000000000000000000009c00000000000000,
0x800000000b216300000000000000000000000000000000000058800000000000001612c00000000000057caf000000000ae800000000ae15b0000000015a2b2560ab8002ac000aa9542a6000000002a4544000000005400014f000538a68000000000014c29652800000000524a400028e00000000000000a314528850c00000,
0x98630a610c1800304604c00000005fcbf17d0005f0bd97a000000001792f05dcbb000000000ba9742e6000000000005c8b880000000000000000000000000000000017000000000000000000000002de000b7000000000b696c00000000000000000000002d65a8000000005a4b400000000000000000000b396600000000165,
0x80034400000000000684001a033e6780019d33800000000000000cd80000000000000000000cd199000000000000000000019832e0000000032c0000000032a6500000000000000000000000000000000000019300000000192000644c80000000000000031e0000000031c0000000031a6300000000062cc5189000620c3800,
0x8000000000000000000000000398000e5800000000e51c900000000000000000e400000071c00000000718e29c4386708e09c037e6f8de9bc0006ecdd1b9000000001b836e6d8da9b4366000000003646c4d81af35c6b4d60003566a8d480035069cd3000000000d29a434600000000000000000000000000000000000000000,
0x9ea3d27a0000003ce000000003cc794f200000078c00000000788f08003c0000000003be778ee9dc000000000000000000000000000000000000000ed800000000001da000764ec1d7000758ea8003a8000000000000000000000000000000000000e980000000000000000000001d2000000e8800000000e81cf39c000e6800,
0xa0540880c00000000000000000008090080000080000000000000000000007fcff00000000000000000000001fd00000000000000000fe1fb0000000000000000000000000000fd0000007e4fc1f7000000fb00000000000000000000001f5000000fa000000000f99f20007c4f80003de7b8f68000007b0000003d600000000,
0x8000000000000000000000000438000000000000000021b000000000000000010d000000000000000008650c21742c0000000042a000000000000000000042800000000000000002134240000000042284107a0e41a0010600000082d052090000000000000000000000000000000000000000000041081c0000000081800000,
0xa4047e8f91ea3c0008ed1d2394708dd1b2354688cd190000008c51822f45c0000022d4588ad150000008a51422744c0000022544888c00000000000000000000000000000000000000444000000000000000022100000000000000880000000000000000000087c000000000000000043c000000000000000021d00000000000,
0xa774ec9d53a2734e49c40000000000000000000000000000009c137a6e0009b5360004d600000000000000000000009a934a684ce99932a644c698930a600000000025f0000012f0004ba97000000000000000004b69692ca584ae9592aa544a694928a5049e939268000000000000049892d2524949091d2324548890d21241,
0x80000000000000000a25440000000000000000000000000000000000000000000000000000000287000000000000000000000000000000000000000000000000000000050ca1542000506a0800000502a013fa7e4fa9f00000000000000000000000000000000013d800000000000004f49e4000000000000000000000000278,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028b51400000000000000000000000000000000000000000,
0x800000000000000000000028e51aa30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0xa974318a147800762a590a62851e001d72954278a147800758a5108e2851e001d5293467eed4700056aa49197bb51c000d8a91463eed47000146a4111fbb51c0031428f42b889063142af8950b006448d20c462742fc791a03a450df0df629431d491a86e458ec0f7f8646c2891861b41b8750761f41f8850862b424003dda8e,
0xa93f76a39e4aa0001e1d53aa2016ab4a2aab288aa4a1aa7284acd20ab147eabd1ef1e469d491aab5524003c3dd054288b1428f000f2550221c50a3c003c553e8831428f000f0d4f21fc50a3c003c153a87b1428f000ef94e21dc50a3c003bc5368731428f000ee94d21bc50a3c003b753286b1428f000ed14c219c50a3c003b2,
0xbc9540003c3aab54801cd289c3469ee599eb14800c4f9e13529b8d3a6cb6648cd7a4035a8f8d5a3ce3c8d3a923514282ae82a154ea88d8a9175ca5451a90754a4fdda8e792a8000787552a8cf3cb012c290019a200e27cf09a94da69d359a54d56cc911af4806b51f1ab479c791a75246a285055d0542eb14a0a35206c548baa,
0x80313e786d992555802d55aa4552a8d53aa214282ae82a155e8f4d5a3c5628fcd6a3ee3c8d159a4135e903a9235362a45d8a96146a41d529356aa49e4aa0001e1d5280734e290d2a7c3469ee5a1f014800c4f9e13529bed992435e900d6a3e3568f38f234ea48d450a0aba0a8553aa2552a8cd8a91762a5851a90754a4fdda8e,
0x80035e9dd558020d6754369b7b2e46ec11040e2a15bd8a19667adc70c498c814522770dea99e1a9e564aa7dda8e75ca54001af4eaaa805ab14ecabd3aaad4e8aad39aa94e4a9d389ae4f2ad5497bb51de1d52800564aa517f8754a0013faa845de1d528002f6a9d16f8754a00037aa600e6a4529a74fa6953e1a34f72d0f80a4,
0xa8e000ac0d7a7c55c018bca642ee97cbaa5e2e6974b8a5c2de96fc3aa52f6a9c000704e6ab40106d39e1acdd58e22f6148607150adf0554b43e0e1c5d4bf3f82913b86f54cee94d2b2553eed473b152c000d7a79558008369c50d66eac3111b0a42c38a856f82aa5a1f06fe2be5b9f41489dc37aa6764a5d592a9f76a39d8a96,
0xc7e0ca1c542b7b1432ccf5b8e189319028a44ee1bd533c353cac954fbb51ceb94a80035e5c5580020d6720369b090e1e23e05e0e2a15bc89b96279dc10b69747e4522770dea99dba99564aa7dda8e758a50001af2deabd3c7534685e53471f4749e8051ad5009d5552775569e55627355a1c5428a44efe1d52a7f550ac954fbb,
0x80948e3e1228f74863d9208f547e3d00024865b5a1598020da738359b99141ea4086d0e2a15be0aa9687c1c38ba97e7f0522770dea99dd29a564aa7dda8e762a58001af2eaac80106d3881acdcc820e72043607150adf0554b43e0dfc57cb73e82913b86f54cec94bab2553eed473b152c000d7973562008359d40da6da49880,
0x9e096828a5788d146a41d8a96754a4c000a4346adc039ab4fe6b5401a94fc69d3e9a54f868d3d9b1522000d72b054caa1572aa5582955b0020d6770369a9728321bb89599882e579e31489dc37aa6792a81d5293f76a39592a90015fc3859c35ead4bb83c49911c1393a00a50d2b1414a44fd2793d49a51515000ea4d091fab4,
0xa434b09052ba3f4ac92515800ea4c51a4143578018bb85a2ea164b98582e215cb78562f6a9c0030e2f11ed5d8031428044f9e09882fa57890146a41e0a9d754a4c000a4352ae8018a13ee27cf04ba1632bc478a3520edd4cbaa526000521a757200c509ed13e7825a0a395e23851a90762a59d5293000290d2ab8006284f689f,
0x808422379078dd41a371058db00084a9a2c0124c38931aa00eab95b1ad5006a53f1a74fa6953e1a34f66bd42caf3c6a9c912a9246aac922ad24a6c548baa52600038db35602955f9aa8f6aec360022f29a4359a70dea9bc3aa50009f587377afc1c15f0010725d41b9740000e81e446a94d0d5ea5a07a6252300989a0f122a59,
0x8a4006284fc09f3caab492aab248aa491aa72456f89bdb52596c895b82396de4d93763566bd57c870f11f02f47b0ac6c548baa52628d483b7532eb14a2b2552000048716865bd618062f2170ba8592e6160b88572de158bdaa70005d9a147b58400c509f713e7925d0b396225c52a83146a41dba99758a5000009636c40d5ac1,
0xa97762a59592a900002438b432e6b14039ad1286a53f1a74fa6953e1ab50668d3dcaf3c6290018a140827cf4aad24aaac922a9246a9c915ca2816dc96db2256e38ecb7b370dd8d59af56124c4047e0cb1ec2b9b1522ea9498a3520f0d4f3ae52aac9548000121c5a197158801cd68943529f8d3a7d34a9f0d5a833469ee579e3,
0x938b704d6d912b70e741be1bf6ec6acd7ab29141ea4086d8f6164d8a91754a4c51a90774a69d8a96564aa4000090e2d0cbaac600e6b44a1a94fc69d3e9a54f86ad419a34f72bcf18a400627cf90a13dcab492aab248aa491aa72456ec9b5b826b6c895b7f38cdf0dfb763566bd58c820e72043647b0b06c548baa52628d483b2,
0x803352ae8d3ab934aae0d1ab735e9dc52ac7564aa5d8a96362a4451a90f76a38000712f2279581aa59001cd48a534e290d289c346258d6a8035ea165a1f09667ae589e7362a45d8a9675ca55d62940001c5581aa14ab1c039ad1286a53f1a74fa6953e1ab50668d3dcaf3c62900189f3f6284f72ad24aaac922a9246a9c915c3,
0xaca008424109070324340a90b0290a8b741e2c3060ac327182c6c59b1514f31d01cbb3ef2d4f68a000643d130a5507c7d1e1aa590ac49489f3c36cc953773591e82e97800c5d56317358a5c56216f5865dd413c353cedd4cbb152c28d483aa526ac95497b54e00004871686b24dfc810e0df49ab491536e4f74b53da6b0038a0,
0x9ab14904801acd00627cf00a14132bc48ccc18cc3ca3b2c2e000800009596014aac1802704c0680744b4d16021344f0c16510f44dc7d1e0a3520ea949bc9540000d58a46284256600313e7a050a03966276630c16265499316e82c04615821146a41d7295786a78001ab14842404acb0084341310b04a4241210704600087430,
0x81542689c0071e6284356780313e78050a0995e246660c661e5259617100800001acda2e3310800841e91c0495841a91905a458320520980e00e89509a27860b2887a26e3e8f051a90754a4de4aa00006ac52314216b380189f3c028504caf1233306330f28ecb0b853458084d13c3059443d1371f47828d483aa526f2550000,
0x80929e00d66c1402104c0600744a84d13f1f478c3848cae3c0c404bcb03c8278018a13db2d053b145a0eb14a0a3520ec54b3aa526000d58a420eb4560b1129ec68b0808000014aa80359b07c0cc18025050084130184180210d59e42d6710959801d1290f44dc7d1e0003562918a2d0496840040092b083d2520d49282d24419,
0x80421a07884acb84e5a40400000a52609ad300e89487a266442f2611fe20eb4401948a2eb4909a27e3e8f18709195c7804f0031427b65a0a7628b41d5293146a41d8a9677ca70001ab1484296a00421a03c8480d0004388310a826b4c0421119883c65a0d19482c6480042545d69008422331078cb41a32a8b14900800105a42,
0x95f83054c0010e62ac6d938035b0aecbc85c000d098747b5aeaecbc85c8f46adbb92bb664998789255c9fe579e3148b55592a9754a4c000716846ad6b0000125700294983405a0980e214b500194862c2ad8709196c7c6571e013c00c509ed96829d8a2d000e8968bad242689f8fa3c764a5dd5293146a41d8a960006ac522d5,
0x97959027cf04af1266b0039a957469d5c9a557068d5b9af4ee2955fab12516c895b763571ed6b94545492515a3f569d4d1403b2ec6ad6b17b54eac954bc9540f0d4f3b7532ec54b0a3520ea9499b1523eed470000e2d09872da00a50c2a9410a84fc2993d0a44ec28800288cb6322d9008424109070324340a90b0290a8b5c1e,
0xad32160388380c824524020000065228bad242689c87a2600e89404a82e3e8e40007161e5dd6d82b284014a082a27e0a49e82888c5dc9da7a0780041b9a28c8b641c9a4ad0acd9608a2ec018b88802de1e0ba86d2e61b24c1df924766431cb9006fdca9466c231dc79407064ddbe935ba282a66a09b96812df9f8b727b850003,
0xade5aa2953f800356ab96e8062e2200b78782ea1b4b986c924766431cb9006fdc79407064ddbe935b96812df9f8b727b8500032f2b204f9e095e24cd6007352ae8d3ab934aae0d1ab735e9dc52abf5624a2d912b6ec6ae3dac22eeb6d872da356b5bdda8e362a45d5293146a41d8a9676ea65e1a9e564aa4bdaa70001c5a12dc,
0xaa7564aa5d7295758a50000712ec5c8ba17813eb84039a914a69c521ad1286953e1a34f66bd42cb43e12bcf1b425b8a9c972a925e6c548bb152cea9498000e26aadc0a55c078e57092148b55d5293000c3cd5adf5ba6a9642af24e27cf0db3254ac499b77358d203847a0bad096e5b9268df4e03aa526ac9548000e2c3e40979,
0x9366ec4aae11fbb747cad91e1684b71592a9774a69d9297754a4c000712ec27d718062e2200b7878924766431cb71e501c1937b96812df9f814000c4fae114ab80bcadeb724d1be9c02ea1b4b986c356b7cbdaa7564aa5e1a9e76ea6451a900001c4bb30f902b88031710ca5bc2f47f3711f4d937a25ade0965b63d36d0f297b,
0xbba534edd4cbb252eec54b3ae52aeb14a3aa5260003880614ab94039a513868c4b1ad1286a53f1a74fa6bd42cb33d72c4f3caf3c6290018a13dcab498aab2616e09ab7c37f205711ab5bed096e09f5c66c548bae52aeb14a3aa52628d483b152cac9548000e25d987ae45c25d43d1730e65e42ec8b3a120ce347b358e189c37e,
0xbb152cedd4cbc353deed472b25525ed538000e25d97300421a068858162120448381084658a0d95a82e5420a94c00800001ad864c3018f8b76342c98b8ac6282998989e622260d5007352294d38a434a270d189635a250d7a8598c8165f9fc9747e65b9f49687c2599eb96279e579e3012b25a12dc21e89b8fa24362a45e1a9e,
0xa7714ab9403a2528a8aba9a34e3e8e4bb2e6564aa5d7295362a47dda8e786a79e4aa076ea65d8a960001c450cb25ce018b88802de1e0ba86d2e61b2491d990c72e401bf2f2b21c79407064ddbe9355629c2e5a04b7e7e2dc9ee35801c50003356b54d4aba34eae4d2ab8346adcd7a7714ab940394a61eb904fae3146a40d8a91,
0xbc353cf25503b7532ec54b0000e2286582e80d31fcdc31206cde896c4a3056d8f5347140508029410764fc1d44c312d2454cb53da4ec21452324d3c5acbb3ee4f42645e3400f0008373451916c83b4520e4d2568566cb0454983bee54a35d141492515b6118f33504b5b18731d019ac00e6ad6a9a957468d5b9a557069d5c9af,
0x97cb68799a289a284014a083b27e0ea261896922a65a9ed27610a2919269e2d65d9f727a1322f1a00780041b9a28c8b641da29072692b42b365822a4c1df72a51ae8a0a4928adb08c799a825ad8c398e80cd6007356b54d4aba346adcd2ab834eae4d7a7714ab9403a2528a8aba9a34e3e8e4bb2e6564aa5d6294362a47dda8e,
0xccd412d6c61cc74066b0039ab5aa6a55d1a356e6955c1a75726bd3b8a55ca51515753468010000035b0c9841c923b2e3ca05cb408c683cc86396e0c9bdbf3f0c503748037edf49adb93dc43d13009592d096e00744bc7d1c9765ccac954bb152cedd4cbc353c6c548fbb51cf25500000e228486ae90c71f4d9310060de096448,
0xbc353cedd4cbb152c6c548fbb51c000388a15d402108a4b41e92909a2741a33a8d9516260de2598368c27e592e74163368c94d6220c62497d688266582e8284014a083b27e0ea261896922a65a9ed27610a2919269e2d65d9f727a1322f1a00780041b9a28c8b641da29072692b42b365822a4c1df72a51ae8a0a4928adb08c7,
0xab3006b619608a64c20d8d0796281ba4c1df924766431cb9006fdca9466c231dc79406b630dc193769e2d5be9356922a6e8a0a99a826e5a0498e80edf9f89767dedc9ee96a7b404ac9684b7087a2642689c1da2928a8a924a2bea68d0d6007356b54d4aba346adcd2ab834eae4d7a7714ab9403a25e3e8e4bb2e6564aa5e4aa0,
0xab2552ec94b8a35206c548fbb51cec54b3b7532eb94a8000e242c1eaeb1a08400451c2ac83d23c190284280210d5d282c66907021464a6c15298c4418c492fad104ccb05d08346710902346ca8c172a0c4c1bc4b306d184fcb25ce5080293d0984ec211410764fc1d45e341148c944c3120f0008373440e4d20040011916cd68,
0x98928a8a9a309f9647a1a78b59767dadf13770472e43879636582918d442002107a4741691506a4642689ca1abc6922a65a9ecb704d5be1bf9021b8d6007356b54d4aba346adcd2ab834eae4d7a7762a54c0100000a56a0d01662e1da419c66fc4dadd1f213c00c50aea14ab9404ac9684b7003a25832053a9a34e3e8e4bb2e6,
0xb7c37f204371ac00e6ad6a9a957468d5b9a557069d5c9af4eec54a9802000014ad41a02cc5c3b48338cdf89b5ba3e4278018a15d429572809592d096e00744b0640a753469c7d1c9765cc0f575ab2552ec94b8a35206c548fbb51cec54b3b7532f054ebae52a0003890b894bb00293d0664ec211410764fc1d44b307148c944c,
0xf1f4725d9733b152cac954bb252e28d481b1523eed470000e242d768052821289f8432760e22e99a8a6646269860700041b97e27a0cc1da2928a8a9a309f9647a1ac8bf98a802e413971874e4887f64a5aa1481f69e2d65d9f6b7c4ddc11cb90e1e58d960a463510800841e91d05a4541a91909a27286af1a48a996a7b2dc135,
0xa34e3e8e4bb2e60001c41e13d5dc38ea52bd48ca2223828278014a083527e0d09d832894bb01eaeb286af1a48a996a7b2dc1356f86fe4086e62a54c0100000a56a0d01683205004ac9684b7187adb0768a4a2a2aea68d0d6007356b54d4aba346adcd2ab834eae4d7a7762e1da419c66fc4dadd1f213c00c50aea14ab9403a25,
0xaf101291c71a451c55295ea434a29052823f49f11c14b425b8c3d6d83b45292515f53469c7d1c9765cc0003883c27ebc004a471c6914712431c29047054a57a8fd2644704ed096e30f5b60ed14a49457d4d1a71f4725d9730000e20f09daef01291c71a451c490c70d4a57a9052723f49b11c143425b8c3d6d83b45292515f53,
0xb521712f8fd09e006285751ac00e6ad6a9a957468d5b9a557069d5c9af4ee2957280744bc7d1c9765cc6c548ab2553eed473ba53428d483b252eeb94abac528000389425e438d23009a94af522a5548695120a5347e94a2382a2800149faf0276bbc9eaee684b7187adb0768a4a2a2a4928afa9a34e3e8e4bb2e60001c4a103c,
0x9ac00e6ad6a9a957468d5b9a557069d5c9af4ee278018a15d42957280744a0f12d2460129152ca434b09052ba3f4ac92515f53469c7d1c9765cc509792b2552ec54b0a35206c548fbb51c00038b495e6014a084527e0f89e8332760b62b99589e636259838925f41e2f128a8aba9a34688266581e468c27e591e86942b65b1f1,
0x9ab5aa6a55d1a356e6955c1a75726bd3b89e006285750a55ca01d1283c4b491804a454b290d2c2414ae8fd2b249457d4d1a71f4725d9731425e4edd4cab255228d481b1523eed470000e2c697a80841a91105a43012b25a12dc42689f8fa392ecb99078cf42234000071a3a4257a1bf9021b9be93562a0f6dc9ec89a62a5a0a9,
0x9b270c4e1bd12d6f04b2e11fbb6c7a6da1e513c00c50aea14ab9487a2600e8978fa392ecb9804ac9146a41d629475ca55dd29a564aa400071686bdc021070324257a10d02b078afd1c2a9060a990f44c42d76b14578d25799425e5d4d1a71f4725d97331a5ea000388035ec7da5d0b5b7c4dda719270472e2984490e1e4d6007,
0xad5352240d188d34a238d388f35e9dc529e395c7825f1fa792a81592a90dea9838af8774a68d8a91f76a39d5293764a5dd7295758a50004318254581d14449105c4f97700abe9568715f000139af95eed096e0000e2be00210d0344240890702108cb14172a1054a600400000d7b10b5dac7c3e3130d2c4431c8b3a11fcdc47d,
0xa9a362a45592a9f76a39d5293764a5dd7295758a500014413e5081eafb00a5042293f07c50c1b93d0664ec16c5732b13cc6c4b307124be83c0020dcd1039348d8463ccd411740a33943bc1b00106b34d1ec2d4981171916cd68566c48a830f292cb0b8b762556c8f0b441332c0f234613f2c8f434a15b2d8f8b521706b0039ab,
0x8e1070006a52bd06e5cd20a4e47e936238280768a524a2b001d49a1b276b40f09eafd0020e4d08372e71802844704e0001d3436b80f09dafc00a5042293f07c4f41993b05b15ccac4f31b12cc1c492fad104ccb03c8d184fcb23d0d2856cb63e2d485c1ac00e6ad6a9a912068c469a511c69c479af4ee294f1cae3c12f8fd3ba,
0x80286304803752a2c4244f9776000041c99d06e5ce2f04e88e0a8a000527ebf89eafd276bf01eafb0768a4a2a2a68424cd6007356b54d4890346234d288e34e23cd7a7714a78e571e0754a4cd8a91564aa7dda8e001d484fb276b4d70a12ff0020e4ce8372e717826c470520001d3436b40f09fafe1e691804d6333c91471243,
0xa3f4ac5097fb5d18ad6c61cc940d31d015cc283728a03903b4e38eb06c0041acd9c9410b2484247f0d0ca0b7b262dcc4ca90080000157d03b4525151524945705808c2b0430b41137a25b6d8f49ac00e6ad6a9a912068c469a511c69c479af4ee294f1cae3c0f154fbc353cac95486f54c1c57c1b1523eed473aa526eb94a800,
0x9b1523eed473aa526eb94a800005c7a18c1221227d820062f2230ba8892e6220b88872de218bdaa70005d9b0c98606014a082a27e0a49e82827609c0014428511d811506260dc0200089660c04a810789692300948a96521a5848295d1fa5600e89524a2bea68d000002e3d05da39436029692300907aa0522a5948696120a57,
0x8e86265480400000a525870e348c025228e2486385208e047e37c1c001a94af41b97388ec081eafb286c04bbb0068c27da109335801cd5ad535e9ddbd12d6ec4a8529e3352240d388f34a238d188db6c7a6591e8b64786571e000e8968bad242689c1da2928a8a924a2bea68d20b0114e6be53faa80dea9838af8564aa5e4aa0,
0xd4f30112cbfc492f28fd5a353172d2c57347140d144d343128515152494572bcf1cb13cf2ccf5cb73e92fcfe3ba534ec94bbae52aeb14a3aa526003a903914a0f0d6b050149ec83a7d2429e47da771f49d47cd82369674eed7e34e1a80106d3bd26181b9528d745044cc18ed80d1c640a44f00294106a4fc1a13b065128c0d4f,
0xcc640af0d4f3b7532ec54b000ea45081e0a535ac24031755645cd589715605bd5797b54e000bb17835ec200293d49c5052993f4a05151514360c003a903c2749058380948e96922a5948696120a5747e95924a2b001d481e14360c96923009284015228ee282115218ec27e0f9208e727a0cc9d82dab66522b993aa66322798b,
0xab14ec6b8039ad6126a4529a71486ac4f1a513868c4b4c640b2e8fccb43e12ccf5cb13ce0ed149454541bd530715f05ed53f8754beed471b1522f0d4f3b7532ec54b3ae52aeb14a000ea45081e313a9e2958500527a1309d8422820ec9f83a8bc66e2918f8986101b001072c15ad0c269c2d1a40a80768a4a2a2a9687c25d1f9,
0x9710768a4a2a2a4928ade4aa0762a58d8a91146a43dda8e564aa4007528625081e24782f0644f0056160149e84c276108a083b27e0ea2f19b8a463e2618406c0041c98068e425a71166b4479a410eb066d6c51c9b2c756c21ba0d4008369b68fc1a4bb0062f29a53e2ae7042d9bd8a171c311be0aa2eaac8b9ab12e2ac0b7aaf,
0xb772eec396990b01c41c0600021d04d8680a4fa3f53d90d4ea4293c91d4ee472bf1aab0a6f2cb9d70d8008359a64e6be53faa80dea9838af8000d09be38e6eec563d30c0020dcd103930ed8463b4915333504cb53da6b0038a00066ad6a9a957469d5c9a557068d5b9af4ee295855501d753874c645b35a159b142aac48a832c,
0x8020d669a3dac22eec3bc3aa54e6be53faa82f6a9c37aa60e2be00010ce3cc51c737c684ddd87804212084838202160521516e8305600400000a5259388492675836002006520359a761cafabf8fd4f80293da634f29893ba614ea98003a25a2eb4909a27826c3487a260dea9838af84e6be53faa8f0ea940010ce3cc51c7342,
0x9e7356b745200355e4c8509eeb704d5be1bb900c40d7b085564f15693d362a45e1a9e75ca55d6294146a41d8a96564aa4003142ec1b6495ca13c5e1888062e21acb786a2e6204ba8822f6a9c001769245e2403104d09e80517800c9f47ea752149e48ea772385d4411731025c43596f0d55f8d558537965cebc933ad204dd86c,
0xbaa526000d75b962972c4fb1400e6ad6a9ad126294f19a912069c479a511c68c46cae3c0279889af6105e5895973af72c9f9b1522ea949ab25520018a3422ec1b64938e6269a53e00a4f69a13aa654ee4713c91df0ea9438af84e6be53faa8001658bcb1227cd68612b05006b0039a513868c4b1a94fc69d3ecc640b2ccf5cb1,
0xaab260ab4988a13dc6ad6eaaf265d4d1a71f44801cab9b152228d483b152c000d75b962972d8a8052821389e8392760e22f99d89a6181c00127ebf81b97307abee23b02286af1a48a96b630da109335801cd489034e23cd288e3462365a9ec98e80a571e0356b75579320768a4a2a2aea68d38fa2400e55cd8a91762a59e1a9e,
0x88e3462365a9ec960792571e0684c4c4f31171e502e5b154928aca2a2a0768a68bad2826c36182ca21ab3fa9a3442689c87a26356b778fa2455e4c80395735ec22dc1356f86ee40310362a45d8a96758a51d5293564aa4001760db248bc31462cc24a1b0607aa10d600734a9f0d1a7b3529f8d3a7d14800c4fb145524ed5393a,
0xa3f1be0e000d4a57a0dcb9c4760450d8303b452515152494560018af52686d201e31700a5041793f05d120bdd4d1cac44a7c140204180210b029060ac0080004258200529200ca430e1c64f41c93b07091804c4d30c914712431c29047023f1be0e000d4a57a0dcb983d5f711d81143578d2454b441326b0039a912069c479a5,
0xc492fb11cbc3762556c8f0a735f29fd5406f54c1c57c2b2552ea9498002f0c55c709f686d15a594407ac680210b02c41c0841b2b5054a60040004258200363001ca743059504d8690f44c0018a89f620c5b8f00864e4318c804212084838202160521516b83054c0031521cc9c860036303ad23009aa261d228e2486385208e0,
0x8002ed1ed8e80a4fa9a53da684f299d3ba664ea99539af94feaa3c3aa50e2be000179638c40bb86f9026ee499d6000c55be38e2f01b58d80842292d07a4a41a92505a48218c659304f8bc681ad91f4f80293d8fc4ea3e53c91d4ee472bf1aab2e75c360020d669a3dabb42689c04a8161e0b38fa3762e0fd88831284bee2798d,
0xf1f4792c4f3cb33d72d0f84b73e92e8fccbf3f931902bc353cee94d3b7532ec94bbb152ceb94abac528000529ab64201cd4aba34eae4d2ab8346adcd8a910006b8d51ac148c81018a0007318618a5500f0d4f0a35200004f2b06b66b58f80527a1309d84b000510a113e28117d8f0062ea164b98582e215cb78562f2c70bdaa7,
0x997aa6632a697a0700041b99b0768a524a2b000d6fa93116940f1a23548bcc900210904241c1000021c4288642b6460000196c00a546978daa3433800006010c4993a0d644021088d541e345058cd41a33a93963a3e56e8c94da3654402000006b6109a2721e89803a25012a0d930c063e2dd8d0b262e2b18a0a662627988898,
0xc172a0cb0b880400000cb5c2b6464352510b48f4786880744b0c16510f44dc7d1c83b45251515249457d4d1d86f54c1c57c0006f0df5cab7e7105ddada7d010c4993a0f64ec78a083b27e0e80014428517e26b2657ad095a54b1be0ed14c4760450d83145454003a903c47ec9404a411e291477a431d891c7323f1c9588cfd5d,
0xbb152c6c54880035c6b194b20356b54001ae358291940ec484025228ef48e39aae997aa6632a697a0700041b98489ac991fb25482c1c9d84b8bcc90a1b066aa465a290307a696c89d1b026bda5914690439b01209181f63e063b0e70ec21bab38771901656205303500284806e0a0100da710830049041d8848118c8b658b15b,
0x8031427b65a0a98f6c74a132a358ca4d7b084e6be53faa80dea9838af8564aa5d8a96754a4c51a902f2c70001761480f5a4b2b31313593349153178d04b53dad6d8f8a000627d7d945455d4d1f2b14e0ec54b0a3521eed4700035a2901e94265401cd48a534e290d289c346258d5b219687c2599eb96279c52328758a51d7295,
0xc4f31ae398d44b307124beb4a15ad184fb44132d0849cb63e32c8f44b03c92b8f0145455d4d1f00950201d12a1344fc7d1bbc353cac954979638ec94bbae52aeb14a3aa526000d683d286c544fb2c0149f487a7b1f89e47da771f49d47cd853795f8d506c004c3c1606b34d11cbc37d26add8953421276e4f65b23c32b8f009e,
0xcb53dbd4d1f2735f29fd5478754a1c57c1796385ed53ab2552ec94b86f54cec54b3c353c000d6943142d299724b21801108008216059078d183656a8f95b21e89909a274163368c94d20e0420a94c001c78040056204210631665a02108a4b41e92905a4841ac888631964c13e2f1a06b630e63a0262e0fee51406260dd88831,
0x86d636e3ca05cb408df49adb93dcc515e3491532d4f6f5347c9cd7ca7f551e1d528715f05e58e17b54eac954bae52a1bd533b152cf0d4f00035a50c50b4665e0293da634ee984bb0062e6a353e9134f24493a9102ea1d0b88722de1c6c31c2904705bf136b747ce5b8ad0d400836b1b71e502e5a046fa4d6dc9ee628af1a48a9,
0xdcb4092ecfbdb93dd2d4f6b5b63e28001f5347cac53800950201d1290f44dc7d1b9426545e58e17b54fe1d528715f09cd7ca7f550ac954bac5281bd533c353cedd4cbb152c28d487bb51c000d68a407a2799800a4f698d3aa602ec018b8a8c4fa4213c9064ee414ba8672e6198b7864b046d23f1b36f44b6db1ea96627c35002,
0xaa9f0ea95d8a96754a4c001ad1480f5988062ee98cb7a8b4f40293e9024f24053b9004ea3fcba8612e6180b885fb006ba3e1ad6f04b2da1e6962265a297d8900c58832d41ac88848116260de0bb0189660da332f62e0fe2798d694cb802000006b603500263411036b1b8a46498a2bc64c13dc794069e2d5be9356922a62f1a0,
0xf8754a9cd7c8715f0ea94980035a0f04f9770daccc9ab7c3796e4f658421f2d054ab2552ec54b00035a27d3e86d692cc8de06c0056108786b34c9f00537d26b1ec2d27b4c69e5312774c29d5305b93d8c3c161766572d054c472f0d215e376254d0849b156596c8f0cae3c027998142655d4d1f06f54c1c57c2735f29fd542b2,
0x94098c30dc71d66b467a49084ac43cd9316e856c8c8581483056086acf62ac5da4b320700041b97301000002949a2eb4909a2700651e09b0d21e899870e300e8978fa3848c025228e2482381218e1a94af5a109395c78223b02286c18a2a2a0768a51fb254928afa9a3e4f80293da634ea9813ca624ee985e1a9e564aa53faa8,
0x9c18f86b4350020daccdbc12cb68795bf136b747c9c3138b847ec84b04860b280400000a5268bad242689c01947826c3487a2661c38c03a25e3e8e12300948a389208e0486386a52bd68424e571e088ec08a1b0628a8a81da2947ec9524a2bea68f837aa60e2be1d5293564aa5dd29a764a5dd62940006b41e09f2eecd1015ca,
0xa930e2be037aa60006b41e09f62acd8a05cb404e38eb4c61872498b35a33cc54acd621e7060093262dc4180242b64643d1371f4701b00106b34d1ed8eb762556c8f0ab2552f0d4f1796381c57c06f54cea94980035a27c1ca47210024bb10c214cd40210d03442c0b10702108cb241b2b9054a7b1e0f6c583ab100c5228e6482,
0xb0e1c7c7d1c2460120e000a451c490c70a411c00dcb9d4a57ad0849cae3c00ed14a494568fd92c4760450d83145455d4d1f3aa526000d683c13ecdcde58421adf49aa7a0156e4f627d6652d054b4862fd4d1f3421272b8f02751f29dc7d2791f75f8d506c0041acd33762556c8f0c7b63a5dd9a2b25529cd7ca7f550ec54b3aa,
0xa771f49d47c9765855f8d3c7a618dd8955b23c41a8014af1261b58db4362fd4d1f3491532d4f6b7d26b6e4f738f28172d022735f29fd5478754a1c57c2b2552ea94986f54c5e58e3c353cec54b00035a0f050b156700508533583056086acf62acd8bbb3401000084b0400a52401947a2eb4a09b0d860b2909a2721e89803a25,
0x8380024ed7e13f5fc0dcb9b42672c559c35d18ad2454cc940f2d4f6b5b63e28001ab14e111d810a561250d8303b4525151575347cf154fbb152c28d487bb51c000d689e078ce8955b23c4ddd87caf126df49adb93dce3ca05cb40843567f1f44801cabab2552ea949bc353cec54b00035a2858a3426720293da634fa3f53c8fb,
0x9eb75ca54523400012cda29e7758a50523400012c5a21e3754a4c523400012bda1aae35ccf958b3f0009f1a13082f2c70d733e0005d9a0a77564aa7dda8e35ccf8000a46809dbdda8e35ccf8002b167eca4d6b3d0006b99f33c07acec001ad67ace84fb370006b41e33c6622954200035a0f59d80527a0e4a084e89a61a2f99d,
0xb523c0ea949caf6860004fb514769f1a1000ea6d411c9766820038fb4f416f25500a46800026634e40af0d4f0a46800026334d3feef94e0a468000261b4c3faef14d8a468000260b4b3f8ee94d0a46800025fb4a3f2edd4c8a46800025d3493eaed14c0a46800025cb483e8ec94b8a46800025bb473e0ec54b0a46800025a346,
0xb3e998d38003946ba310d733e98cd340038e6b82f4d733e986d300038b6b62ecd733e982d2c003896b42e8d733e97ed28003876b22d8d733e974d24003826b02c0d733e972d20003816ae2bcd733e96ed1c0037f6ac2a8d733e968d180037c6aa284d733e966d140037b6a826cd733e962d10003796a6254d733e95ed0c00377,
0x90f6bfc7da7a136c09f1a1176682e25ad37f6ace51aeb7c6aade5a98076bce2dadb7b6a90c1b238e6b8e09ac0000d60e49eb675a484db0000a2ed998690f6be00209b6559443daf800860d9115f536a000124b63455d4da800028ad8914f536a00001db6144fc7da7800426d811371f69e00087b5f44bc7da780000ed78641ae,
0xb580001ac8403927eda585c180270580894360c27da8c306c9d4da8000078015239096d0c8e1516d216916978d9414021088d821a07a9596884e59d07b2741ac899187e6261a6479d28fe6d6c911ab04425ab19868c5fe2d0488940cdad11eb2c75402000006b618d07990c721930839247518a06e9006e40497265822a4c1db,
0x839282da8042114968352490c00882c6910702e42c0b20f1a3484af41d2bb06cad51f2b6c643bb170ed214e3c833876208ad86228d30c734a31714020c4e07c010000035b0c683cc86390c9841c923a8c5037480372024b932c115260eda136c1c7da790f6be5d9a0b816aedfdab27c68401daf4306c8e51aeb7c6aae39ae382,
0xd2b2d14a4b34252cb49cb1c232c4c8c3f3210fac7c3e48f3a5234e8c8b39b6488d5902336388c356330d50cb35232716824c5808f1582280400000d6c31a0f3218e4326107248ea3140dd200dc8092e4cb0454983b7c7da7a136c043daf976682e2dadb896b4e1daca7c68401daf4306c8e51aeb7c6aae39ae3826b000035908,
0xd8822b60081b5432cd30c73442f3160234500811201693a00a505b513f6d24f5b380400000d6c31a0f3218e4326107248ea3140dd200dc8092e4cb0454983b643daf976682e25ad3816aede5a9a7c684515b10076bd0c1b23946badf1aab8e6b8e09ac0002841ac840396d691d07008214011068d74163588381b4223548681a,
0xc983b650d8323f64bd4da82496c6515b127c684e2dad976683c7da783b6c201daf10f6bf0c1b238e6b8e09ac37c6aae51ae8000781adb6b268bc66e2618469043ac21ba6b447acb1d528ad893e34271cd71be355000508358376d80108681c2160608381084a5960e95d82a5319087d6321dd8886391a746429c78fa6bec8119,
0xd8336ed2c8a58738ad4c8c58f39e1b00106b6da515b127c684e1dac8715f01bd5337f6acdedaa3796a7d4da80000780e5b72514840249f00548a3c0a0849abe6662d9986ae46ac99d2482c1e4707e276a199116748eda21301d210dac9eb670700041bb6c00800001ad80125c9930836341e58a06e65822a491d490c722401b9,
0x83b6c21c57c06f54c0001e247628dc59190d51242d4410f6bfc7da78002844f615a466e00448432d82e541888638fa6c1898698fe6d98b8769067100494b61e16e3d9a8e3ed3e09b652ecd05bbb526fed59bdb546f2d4c0006d418015b78052821149f83e27a0cc9d82d8ae64e2798b8965fe24979286c19a2903b026c5a3909,
0xd9723cd6ccd93c00b17d8f14360cc4c34c7f36c024a5b0f0b71ecd406c0041adb68360020e5b70076bc5d9a0b8e6b89f1a11456c40edb0c136caddda90715f01bd5337b6a9d4da80000784e8a013e6e60560c153218c6087b5f00000d93b156e4439a4985b086f6a88ea9021b8360020d6db41b001072db93e3426f8d54bb341,
0xa7c684925b1b8e6b8df1aaf536a001daf4136caddda90715f01bd5303b6c20001e24027edd86720c6df46ca8b130d31fcdb176682dedaa0000da015ba80000adbc01b7241ac89898698fe6d80494b61e16e3d9a800ed7a09b652ecd05bbb526f6d500006d62ac9dba372628dc5233708545ac0100000adbd06b2264c20e491d8,
0xa442100110600841634c83819216051088d041e33e9116083c57e0c153a385518d07990c72ac591669e642ab8ed21aa292200948e3cab119c6b447acb1d892620d93b746281ba401bdb0a439a49844869462683a286c191fb2506c0041cb6e00400002b7501252d8785b8f66a0360020d6db78fb4f21ed7d09b602ecd05c1358,
0x90f6be5d9a0b8e6b801daf03b6c304db2b776a41bd530715f00001e3790129152aa434a8501b993f6ec9047893b097588ce45e3368fd928360020e5b72476ee925b1f536a00edb0800078d6dbc11e6b6672cb1d8ac63ca4988364edd18a3710d800835b6d06c0041cb6e4f8d09c735c2ecd041db610e2be037aa60000f123b77,
0x9db6c048035002b38ad4369a928ad88bb341078de5ca35d4f8d0837aa60e2be0d733e6eed480057f6f4dcca083b27edda26184482c1da410e276a1ec21bd214c8c86acf9021ba1516b62adc993083924762cb91e6b6de123b7700400002b7506c0041cb6e01252d8785b8f66a0360020d6db4a1b06ea6d413e342e3ed3dbe355,
0x200003b5e012df801b8000ae040038229345db34136cac39bf80000ae04a3c136cac39bf800006e0015c466f8509be80061cdfd4083c6f2509be800012df9811456c5119be000284df4bb83c6f2d0dbd80088cdf07f27c6855fdbd000686ded6cb2c115194d2c98]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 4) (rowVec 5 12) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 6) (rowVec 6 14) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 22) (rowVec 7 30) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 3) (by decide)
    7 lower_1

def wit7 : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [3, 4], Gate.mk GateOp.or [5, 6], Gate.mk GateOp.and [2, 8], Gate.mk GateOp.or [1, 9], Gate.mk GateOp.and [2, 7], Gate.mk GateOp.or [0, 11], Gate.mk GateOp.and [10, 12], Gate.mk GateOp.not [13]] 14

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit7, by simp [wit7, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95302__k8

theorem PEqualNP.Outside.V_meta_95302__k8 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9758097261944581616668676456271279991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9758097261944581616668676456271279991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95302__k8.upper, PEqualNP.Outside.V_meta_95302__k8.lower_0⟩
