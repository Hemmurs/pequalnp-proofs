import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94740__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (6933449741344943503925176714569144183 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (2260595353721978751 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (355940151 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (tableIndex x)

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
0x827000098128240460000000000000000000000000000000440840000000000000000000000100000000000000000007c0000003c00000000000000000000000000000003a070000000000000d800000068000000000640c01702c0000000002a000000140260480880002003c0700d01802c0500901001c0300500800c01001,
0x85000000000000000000278000000000000009c000268000000000004c00012c00000000000250000921200000000011c00000000000000000001180004500000022043084104200000000000003f0000000003e07a0001e03b0740001c83806e0d81a8340000cc190000000c41800005e0b8000000000b40002c0560a814828,
0x80000000000000000000000000fa0003e0000000003d87a0001e43c0770000000007600000000000000000000000ea1d0398720001c4000000e01bc3706d0d81ac35000000000348680ce19832864000000000630c4184000600be0002f05d0b816c2d0590b015c000560001542a0530a4000000000000000000000000000051,
0x89e0000004e80013826c4d0990000000009800025c0009612a25049892122240478000000000008e11a23045800000000000000000000000000000000000000000450890000000000000022000000000000000000000000000010e0004300000000000085000000000000000000000010820c41000102200000000001fc0007e,
0x800000314000000000000000018830c610c11802fc000000000005f00017a2f05d80000000000000000000000ba00000000000000000000000002e45c0b716c2d4000b4000000000b30000000000000000000000000000590001622c0578ae000000000000002b4560ab1542a4540a714c29452000146000510a114027c00000,
0x8000000006d000000364000000000006c0000000006b8d600000000000000354000001a834c690d1000340678ce19a000000cc19600065000000000000000000000000000000000000000000000000000006480000000000000000000000c800000000000000000000000000000000018e000000000000000000000031800000,
0x8f71ec0000000000000000000000000000001ea3d0798f2000000000f10003c077800000000770ed00000076000000000758ea1d23a00000000039c730e51c838c000e21c23806f80000000000000000000000000000006f0dd00000000000000000000001b800000000000000000db000000000000000000000000000000000,
0x8000004448800000043c8710d0000008610b000000000000000000010a2120008410720c0000000020a0008210320440400000000000000000000000000000000000000000000001000000000000000000000000000000000000003fc000000000007f0fd0003f07d8000003e8000f90000000000000000000000000000000f8,
0x8000000000000024c000000000000000000000000000000000000000000000009280000000000000000000001242460000000000048800000242000000002400000000000000000000000000000000000008f91e0000000011d2380000011b0000000000000000000000234464000000004600000000045c8b11500045089912,
0x8000000000000000000000000000000000000000000014628a00000000000510a1800284000a094027e4f89e8002784ec9d1390000009c000000000000000000000000026e4d8000000004d49a133264000001312604bc9712d2584ac95129250000001270000000000000000000000000000000000000000000000000000000,
0x800000000000000000000000000053c00000000000000000000000000000000000000000000000000000000014e0000000000000000000000000000000000000000000000000000000000534a60000000000014b294000000000005240000000000000000000000001480000000000000000000000000000a380000000000000,
0x800000000001700000000000000000000000000000000002de5b8000000000000016d2d800000000000000b596a000000b4800000000b4167000000000002cc594000002c8000b19622c2000000002c057c0000000057800000000574ae0002b6568001592b055c00000000558aa8002a800000000000000a99522a254000000,
0x98d31862cc5000312620c3800000000c31850000000018400060c00182302600bf800000000bf17d2f8000000000005ecbd0000000000000000000000000000000000000000000000000000000000000000001792f05dc0000000000000000000000000000005d8000000005d4ba00000000000173000000000000005c8b8800,
0x80035e000000000000000000035c6b4d600000000000000000000d580000000000000000000001aa35200000000350000d39a634a000d21a3344000000003426800000000000000000000000cf8000000000019e000000ce99c00066ccd000000000000003320000000033065c0019632a6500000000064cc919132063cc7000,
0x800000000001e1000000000003c0000ef9de3ba000ee1db00000000000000768ec800000760000003ae758ea9d43a6748e89d039e738e69cc396728e49c8000000e39c638a710e19c2382000001c037e6f8de9bc3766e8dc8003706dcdb00036a6d0d9800000000d91b136000000000000000000000000000000000000000000,
0xa014007fc000003fc000000003fa7f0fd8000007e8000000007e4fc0003ee000000003ec000fa9f4000000000000000000000000000000000000000f980000000000000000000f91f13e000000000000000000003de00000000000000000003dc000f68000007b0f58003d47a4f40003ce798f2800000000f21e33c400000000,
0x80000000000000000000000000000010e800000870000000000000000000086c0021a0000010ca1842e00000216000000000000000010aa1400000000000426001090000000010880000084107a0e00000106800000000000000000000020c00000105800000001052090008210380040c8150200000080c0000040400000000,
0x8000008d0000000000000000046600000000000000002320000000000000000118800000000000000008c117a2e45a000000004580000000000000000000456000000000000000022a4520000000045089d132254480011180000088910a200000000000000000000000000000000000000000000000087c0000043c00000000,
0xa574ac9552a253000949288004a093d2724d49892d250000009252424748c0000024548890d210000009052023f47c0000023d4788ec000000000000000000000000000000000000004740000000000000000000472000000000000011c000000000000000000011b8000000000000046c000000000000000023500000000000,
0xa92522a4147a8e51aa30000000000000000000000000000000a2d45289000a214380050c0000000000000000000000a1542283504a054027f4fc9f53e27b4f49e4002784ee0013b2754e89cc00000000000000004e49c53826f4dc9b53626b4d49a5342674cc99532000000000000004c698930a604be9792ea5c4b69692ca58,
0x80000000000000000aa15380000000000000000000000000000000000000000000000000000002a60000000000000000000000000a94000000000000000000000000000548a8d51000542a800000053ea794ea9c536a68000000000000000000000000299530a5d4b0000000000000052aa50000000000000000000000000293,
0x800000000002ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000554aa400000000000000000000000000000000000000,
0x80000000000000000001592b1560abc0000000000000000000000000000000000000000000000000000000000000000000000000000157000000000000000000000000000000000000000000000000000000000000000000000000000002ad0000000000000000000000000ab000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0xabb45f8a159800762ae915e28566001d72b94558a159800758ae114628566001d52b7497eed5900056aad9257bb564000d8ab5493eed59000146ad11dfbb564003142b345988911b142c989516806478d20c862745dc792603a480df0e762945fd492686e488ec10378649c2892461b44987512e1f44d88513e2b452003ddab2,
0xf8754eb1c05aad2a4aaca8aa92a0a9ca7ab34b0ac52b2af4a9c792675249aad55b000f0f7416323ac50acc003c958a8e7142b3000f1562238c50acc003c25868df142b3000f0561236c50acc003be5828d7142b3000ef560234c50acc003ba57e8cf142b3000ee55f232c50acc003b757a8c7142b3000ed15e230c50acc003b2,
0x80734a274d1a999668085200313e7e0d4a8934ea1ed992835e95cd6a5535694f8f24cea493450a21ba0b1953ac7362ad5d72b9146ad1d52b7f76ac9e4ac5001e1d54ac83fd2c04b8a40066880389f3f06a5441a750c69542db324e6bd2b9ad4aa6ad29f1e499d49268a1443741633ac57028d5a1b156aea95bfbb564f2562800,
0x80b556b2554ac854eb1c50a21ba0b1957a5435694d58a5635a9578f24c566960d7a57ea4934d8ab5762ae851ab4754add5aab6792b140078759401cd38a534aa68d1a9996881c5200313e7e0d4a8ab664a4d7a5735a954d5a53e3c933a924d142886e82c654eb1d54ac8362ad5d8aba146ad1d52b7f76ac9e4ac5001e1d55ac9,
0x9e60da716c8921b0443038aa36f628a59a0271030e60219148a4837acb77ab01592cef76ac9d72b90006bd3aacf016ac548aaf520ab547aab51caa546aa75186b94a2b556deed59787594001592ce48fe1d650004feb3523787594000bdacc48be1d650000deb2c039a914c69d4d9a553468d4ccb440e2900189f3f16cc952ac,
0x8062f29fcbba7a2ea9dcb9a752e29ccb7a72f0eb28bdacc0001c139ad20041b4f186b3936388fd852261c551b7c1572d103b8717b2fd0a8a45241bd65bba57eac9677bb564ec55d00035e9e5688020da754359c9b0c45ec29120e2a8dbe0ab96881dbf8b196e82c522920deb2dd92bb564b3bddab2762ae8001af4eeb400106b,
0xcb3404e2061cc04322914906f596ef5602b259deed593ae572000d79715aa008359da0da6f6438768f817838aa36f2272589fe7042e25d210148a4837acb76eaf5592cef76ac9d62b80006bcb7ad4527d4d26179507c7d28a7a0146b54f27559e9dd682795a29cd69071546291497875949fd66ab259deed590005606bd3e2d3,
0x9024824051f90000092196d685b0008369e20d67224507d9021b038aa36f82ae5a20770e2f65fa15148a4837acb774afd592cef76ac9d8aba0006bcbaad70041b4ea06b39120838c810d61c551b7c1572d103b7f1632dd058a45241bd65bb2576ac9677bb564ec55d00035e5cd6b0020d6794369c491a2023f0640e2a8dbd8a2,
0xa950780041c99406e608a1a6f2829aea90f1a9a3a01da4128a9091fad9001d49a534568490121adb04e4f002c463004ed4a83c0020e4c383730450d371414d44fd33d4e1d75347383b4825152123f5b2003a934668ad0920ada3000f131c4704c4e8029434da5053493f4cc4f532145484003a934247eb6404a4720891481a43,
0xc4a3125054c13f52e4f54b13b52a0f0008393400dcc155a1f3534752460129156e2435b69056d23f5b20ed2094548492521800ea4c7da9312620d29a3345684b741494000b118c013f52e4f54b13b52a0f0008393400dcc11434e15687c54d1d20ed209454848fd6c800ea4d49a2b4248090922adc0504f802c463004f54b13b,
0xbbd580ea95b8001486a5710031428384f9f79742ce57890146ad1dbabd754adc000a434eb84018a140827cfbcb41492bc478a3568ec55d3aa56e000521a55c000c50a0413e7de5a0a395e23851ab4762ae9d52b7000290d1adf00e6ad4e9ad53c6a54e1a75366954d1a35326c55a80035cac1532a855caa9560a55bc0c4a1005,
0xab5754adc00071b66ac052ae736f1ed7186c0045e54206b3681bd65f875940013eb0e6ef5f8382e60020e4bf0372fa0001d03c88d529a1ae54e20f4c8a460131341ba454e090d37a414dc8fd36a49486003a931469050d720062ee168ba8592e6160b88572de158bdacc000c38bc47b5c600c50a1713e7de600be95e24451ab4,
0xab8564b38000090e2d0cb7aeb00c5e42e1750b25cc2c1710ae5bc2b17b598000bb3428f6ba8018a141c27cfdcba16b2c44c0a554228d5a3b757aeb15c000012c6d881ab5d2021088e141e381068df41637800212a68ba049b0e2566a803aae5bc6b54f1a953869d4d9a553468d4c9af5472bcfd2a724eaa4942ab252ab4951b1,
0x937b644c1c41ea6f671dbb1b835eb56468808fc1923d857362ad5d52b7146ad1deac075cae5592ce00002438b432e2bb0039ad12a6a54e1a75366954d1ab54268d4ccaf3f4290018a141e27cfe2ad254aac94aa9250a9c93dbe28d6d49adb2260e08efb79380dd8dc1af5a921c3b47c0bd1ec2b1b156aea95b8a3568edd5ebac,
0xa9b34aa68d5aa1346a66579fa14800c4fa091428155692a5564a55492854e49edd944b70502d91306fe75dbe1cf6ec6e0d7ad69041c64086b8f6160d8ab5754adc51ab4764aedd8aba564b38000090e2d0cb9aed00e6b44a9a953869d4d9a55346ad509a35332bcfd0a40062850c09f400ab4952ab252aa4942a724f710a65b7,
0xcb440f2cd014b13fc6c55abb1574eb95cbac57000038ab03542957780735a254d4a9c34ea6cd2a9a356a84d1a9995e7e85200313e85050a0555a4a9559295524a153927b86522dc140b644c1c39e46f873dbb1b835eb5e4507d9021b23d859362ad5d52b7146ad1dd2bf762ae9592ce00002438b432eabb8039ad12a6a54e1a7,
0x92f6ee6e63d05d2f0018baaee2e6bb4b8aec2debacbbaa077ab01dbabd762ae851ab4754add592ce2f6b30000090e2d0d789cf9021bdbe9406922aadca0596a810d600714000cd4ae234eb84d2ae0346b7cd7a9214abbd592ce762ae8d8ab5146ad3ddab20001c4bc89e5606a978007352298d38a534a274d189735aa78d7aa3,
0xc160290940f0a3568eb95cbbd580000d58a42120257a00421a0948582421208c8382200043a182f30084240f1070364340c10b02f090b941e2db060b280021cc518d320012bc80210903c41c0d90d03042c0bc242e5078b6c182cac846031b16ac54544c142f2ed074b54082800190f47c29550f1f4a66a9782b125c27cfc5b3,
0x9f714288257892998325879546585e69a2e84268fe182f321e8fb8fa53146ad1d52b7792b14001ab14904801af600627cfb8a14412bc494cc192c3caa32c2f2008000095e8014b1c1802d04c0680747b4d17421347f0c17990f47dc7d298a3568ea95bbc958a000d58a46284257a80313e7fc50a1796627a600c062658190172,
0xaf8216bdc84af500e8f487a3ee3e94c001ab148c517ca624200200496541e98506a6041697e0c8184268fc0071e6284357c00313e7dc50a2095e24a660c961e5599617a00800001af6a2e33d0800841e9780496541a97505a5c83205e0980e00e8f509a3f860bcc87a3ee3e94c51ab4754adde4ac50006ac52314216bdc0189f,
0xc135f8021088cf41e339068cd41633000212a2ebec0421119e83c6720d19b458ab00400082d2c8092ba00d7b41402104c0600747a84d1ff1f4a6c38494ae3eec404c4b03f6278018a14092d0543145f2eb15c0a3568ec55d3aa56e000d58a420ebe974b112bac68b6808000014b18035ed07c0dc1802b050084130184180210d,
0x89e006285024b4150c517c80747b45d7da1347fc7d29bb2576ea95b8a3568ec55d0003562917f00421a07c84af484e5d40400000a55a09afc00e8f487a3e6443126121a20ebe801955a2ebed09a3fe3e94d8709295c7dc4f0031428125a0a8628be5d52b7146ad1d8aba77cb04001ab1484297e80421a03c8480d0004388310a,
0x805286154a085427e14c9e8522761440014465b191810042120788381b21a060858178485c20f16b8305840010e62ac6d90803602b8cbc85c000d098747b600b8cbc85c8f46e1bb930b664ad8789355ca76579fa148bf9592ce754adc000716846ad7f8000125a0029568340660980e214bf40195562c2b58709296c822571f7,
0xc8c3d5218efc8039ee54a9b61194e24a638328cdf4a05d1443335105c54316fd07db940a280019795e027cfbcaf1286b0039a95c469d709a55c068d6f9af52429573ab125b6c8983763711ed8014548492521a3f5b3d4d2003b2fe6ad7f97b598ac9673c958aef5603b757aec55d0a3568ea95b9b156beed590000e2d0987303,
0x977608c39819ab5ffeed591b156aea95b8a3568ec55d3b757aef5602b259c5ed660000e2d0982afc2160388380c824558020000065568bafb4268fc87a3e00e8f404aa0e3e9400007161e5dd8202a284014a082927e0a09e82788c6009da950780041b9af8c8c081c9b1ad0b619608d2ec018b88802de1d8ba86c2e61ae4c1f6,
0x92c13e7e2d992f5624f9bb9b96901be3d05d684c16dc93f6fa741d52b7564b380007161f204bcb075fc2954e800356ab9830062e2200b78762ea1b0b986b9187aa431df90073dc494c706519be940b8a862dfa0fb72814500032f2bc04f9f795e250d6007352b88d3ae134ab80d1adf35ea4852ae75624b6d91306ec6e23daea,
0x9ad12a6ac499a953869d4d9a553468d4ccaf3f4290018a141e27cfe2ab2536f8a35b526b6c8983823bede4e03763706bd6a4870ed1f02f47b0ac5b8032ad295714a5b893d65c44034260a5cc359750d8a9c9c2a92736e49fb7d3a05e5839b156aea95b8a3568edd5ebac570ac96717b5980003897661f20646b0860c6a9782af,
0x8000e25da4017813ec28039ad12a6ac499a953869d4d9a553468d4ccaf3f42900189f400ab4955b726f6c89837b38edd8dc0a1430aaca49af5ab1f83247b0af710a617000ce20f516f0ff2358417960eaa49caa72716e49fb7d3a05d4361730d6d09829b156aea95b8a3568eb95cab259cef56017b5980003897661f20584807,
0x8712ecc3d869b98f4175bb12f2f0c2ad91f8684c15592ce754adc000712ed2004fb0c00e6944e9a312e6b44a9a953869d4d9af5472cd014b13fd2bcfd34260aaac9d2ad2766c55abae572eb15c3aa56e00038db9354295858062ea1f4b9871916792419d770c521bf144b84852dd2092de1a4b886a2f6b31592ce774afdd92bb,
0xb1414ec4c4fb111326a8039a914c69c529a513a68c4b9ad12a6bd51cc04332fd0acba4212dd05cb440f2cd014b13fd2bcfd0095e2d098290f47dc7d1e1b156aef5603ba57eedd5ebb2576ec55d3ae572eb15c3aa56e0003880614ac38499aa6172bcfd0a400627d860a140b6e0a037c39f20584ab259cec55d0a3568ea95b800,
0x9ea90c77e401cf2f2bc1c494c706519be940b8a862dfa0fb7281450003562a2cd6007356bf8d4ae2346b7cd2ae034eb84d7a9214ac380395761ec34bdacc564b39deac076eaf5d8aba146ad3ddab2362ad4000712ec2798780421a07485819212050838108465be0d96682e57a0a95b00800001b016402fd8f8ba6342d18b8ae,
0xa0f1aa8446b0000e347484b120084340e90b0324240a10702108cb7c1b2cd05caf4152b600087310624c598f005622018b88642de178bc85d8fe71e3e9c08f66e4ba86c2e61adbd1376f04d5bb12f900c32db200b687f2d91f813cc3da13052f6b31592ce75cae5d62b8754adc000712ecc40031711005bc3b1750d85cc35c8c,
0x93d04e4ec1300028850a23b1600a4f42413b07e5041b13f06b160d3c5233b130c8800288d39aa1426900f58a8052821249f84127a0d09d8338b26922999b89a6340014469cd50a1348072c513883d33a91804c53086915382434de9053723f4da92521800ea4c69a714362602106a5b41696804af1684c1509a3fe3e940bb310,
0x9c06f04d6da1fc21e8f804af1684c1403a3de3e940bb31077ab01592ce76eaf5d62b875cae5d92bb774afcd8ab5f76ac80007113ec558d00107266c1e9978a41062703b0000e9a5b4e06c4fd8c80107266c1e98a8a4102250300000e9a3b4e06c4f58c0010726901e9858b011e2402c0000e9a2b5406c4ed8b8052820a49f828,
0xc870f28300431b2d682d2cc1f036418021096248446b20f1aa4340c10b02f470b14182c284d1f83b48251521753498d104d4b03f6d18504b23fed2857cb64106b0039ab5fc6a5711a35be695701a75c26bd490a561c00800005622c7c3f48b3c8e18a45c2428c5c3a4833aedf8a25ba412c4c3447f38ede89bdb6400c443147d,
0xa03b70501be1cf9021b4d6007356bf8d4ae2346b7cd2ae034eb84d7a9214ac3803a3d62ac68a2a42ea69338fa502ecc40d8ab5564b3bddab2762ae80007113e5058d8010726901e99d8b0126298422800149fb1927ac609db1706e5f223b16286c4daa8c298285ae214c69e2ddc41ea97683646882b7c5199097170477e948da,
0x9a95c468d6f9a55c069d709af5242958700747bc7d2817662152d8e3b1574ac9673ae572eb15c1b156beed590000e227d8e80948e399228e5486391208e347e38987b0449290fa9a4ce3e940bb3100001c6a5b1c01291c732454d95297283d32290d35a414d48fd34c4d06cd0982b0f6080ed20a4948711d8b1435c8d24554b5,
0xc8039edf4a05b940a2800189f63a2958710f47c02578b4260a01d1ef1f4a05d9882b259cec55d0a3568edd5ebbd58000038b12620c598f0052760b09e83027e0d62498589662a26191078b94a0b1b88ec58a1ae46922aa5aa03b70501be1cf9021b58ab1a68c281a209a9647fe581fb684c141da4128a90ba9a4c35801cd5afe,
0x9a55c069d709af5242958700747a51521753499c7d28176620ec95dab259c6c55afbb564edd5e8a3568ef5603b1574f25628000e2c5d8fa624200208600441e35c85819a3e59e0d9664268fc8481482e579068d4a3657c8381082a56d058d0a3257002000006c05900829187a9c494cb8a8618d07990c77dc1946b7e83d8a06d,
0xf1f4a05d9883ac570ac9671b156beed593b757a28d5a3bd580ec55d3c958a00038b1164082a5b8afb76511a59976fe75e2703d9041d0a13150780041c9b1ad0b619608d9307d9ca953ba288524a436c232a66a200769041b97da96c71a13056922aa5aa046aa30a60a1769e2de5da0e14000c4fb1d35801cd5afe352b88d1adf,
0xabd762ae851ab4362ad7ddab20001c5909fd96226ada93568a615bc9c08900ba3e062284c541e0010726c6b42d86582364c1f672a54ee8a2149290db08ca99a8801da4106e5f6a5b1c684c15a48aa96a811aa8c298285da78b79768385000313ec74d6007356bf8d4ae2346b7cd2ae034eb84d7a9214ac3803a3d28a90ba9a4c,
0xb7b38f1281947e0d0c498f311640c5d8f94262a0f0008393635a16c32c11b260fb3952a6d8465355184d3c5bb4915574510ccd4413050bcbb41d2d5020a00060dcbe89f63b52d8e1ac00e6ad7f1a95c469d709a55c068d6f9af524925219454840ed208a561dd4d2600747bc7d28176620d0982bae572ac9673c958aef5603b7,
0x97b598000a19762dc5c13e17864a0293e90f4f24393b90d4f64513a911b0470ac29ca0d4008369cb4e6c893facd0deb2c38b21000d19be37b62b205921c20d400ac190f0da72d3e00a9001b93da7e4f29f53ba7c4ea9ec37acb0e2c8539b224feb37c3aca000d19be37b62a5dd91ad20e2c8400273644806598a0b6e4dda398a,
0x9406922aadb201ba2886dca0596a8105000313e7fe598a014aa881e27148c02522a704869bd20a6e47e9b524a43ea69338fa4f2f6b3037acb0e2c87c3aca564b39d72b9792b15d8aba146ad00014368c6b59380a4eea053ca824f6a0d3aa802f0c97c3aca4feb3539b220005d8b71432e09f1930062eaac4b9ab0ea69338fa4f,
0x9aa0d65cd958073522f8d38b334a290d18a398285e5da0e96a810d8ab577ab01dbabd762ae8001ac3546b850b2a0041b4e306b3841bd65871642002c147e6f6ca4031750cc5cc3297b598000b71702ec5e23fb2800c5d446173117264fa86c0041ace158321e5e54227c64c5c43516f0d320592177646c517237a26ee54a9b7d,
0x9ae65a01cd48a634ea6cd2a9a346a665a20755650852003b7651050b2a6fe744d7ad79061c8ba0062e6cacd8ab5762ae851ab4564b38bdacc0006b0b71702ed61cbc09e54caa0d506b65801cd38a5352a70d2a9a346a665a20714800c50b2a55a50edd1456fc74cd7ad69041c4d8ab5762ae851ab4564b38001acb0e279532a8,
0xa4f0deb2c38b21564b39d72b9f0eb2800143696d15a3315900cbcff4b0138291491ae65aab499aab2656d09b37837c1b00106b6586ad832af278aa49caa7270eb15c7bb564ac96706f5961c590800358c54b71702ed606c397813d6e197007352a70d3a9b34aa68d1a9914800c50b2a362ad451ab40006b04f2a65506a9552ac,
0xb4b620d14d63482f16e59889c9627f8d732d14800d54931b684d9d62b8146ad1592ce0006b1552ac140de5531aa13ccc00106d39a1ace437c27f6e19709f4016dc9bb7b6531fd9458321e5e54258623360085d8522a9f1931770dc5c43516f0d26b593b493251301c03c4e291804a454e090d37a414dc8fd36a49487d4d2671f,
0x9a714a6954d1a35332d1038a4006285951b156aec55d0a3568000d62a65506a84f1ae66401cd78ac352244d389034a23cd188e96a80e571f713ccc0d5b0654e50557934b74516da1366fc755bc1be0d8008359c9b0c466c010bb0a4553e2935624f450a056f84fd5693b5564e8d8ab5762ae9d52b7564b3837acb0e2c8400752,
0xb13356cd503cb5156291493b1575eed592b259c001be1af66881e5a8ab148a48d733213e802db937356c19bdb2455e4f1be9405524e553938b72cc4bc86f900cbda49928980e1a21848920b41e27148c02522a704869bd20a6e47e9b524a43ea69338fa4f35ac9dd8abaf76ac9592ce75cae400143696c41a331566601cd48a6,
0x9ac3546b99c80734a274d1a999668085200313e7e0d4a8934ea1ed9928550cd850a05b70cdcd8ab575cae451ab4754adfddab2762ae8001ac3546b95333866c6bd9a37d280aa49caa7270ac9670003586aadc33700e6a4489a7120694479a311d2b8fb89e664ea95b9b156a001532a83586b8d53364052c84f8a45fceb95c800,
0xb396f84fedc337356cd58ab3335ac9da398a8940c9a21848920b41e27148c02522a704869bd20a6e47e9b524a43ea69338fa4f0deb2c38b212f6b33c3aca758ae3ddab2564b3800143696c4189b3a3fd2c04b8a40066880389f3f06a5441a750c69542db324ea999c0a140b6e19bbac57028d5a1b156aea95bfbb564ec55d000,
0x9735ac5c56a96f5a89f1698a4524ac548b7c27e6b99cdb866ed10c244905a0f138a46012915382434de9053723f4da92521f53499c7d2786f5961c59097b599e1d653ac571eed592b259c000a1b4b6206b0d533b3901a8014810da1b4df3791385d80317950960085cb13fc5d56b9735ac5c56a96f5a89f1698a4524ac5489ae,
0xb3d00000d80805622c805fb1f174c685a31414f3010ccbf42b2e9084b440e2917f00747a43d1f00953ec4d9d34a32d13c1e03c4e291804a454e090d37a414dc8fd36a49487d4d2671f49eef5603ba57eedd5ebb1574000a1b166206ad9e06d62a0e2401c889a64835002690cc4369be6f2270bb0062f2a12c010b9627f8baad7,
0x91bafc6dec59dd0d8008359b38f6cf58782b88e605c19466ec4bda1094b7e836d91f895c7dc4f00369c2d850a0e14aa881e27148c02522a704869bd20a6e47e9b524a43ea69338fa4f4e6c893facd0deb2c38b21564b39dbabd754adc51ab400050cd6cbb67ca113e3262f0b8cbb85a2e215cb7856f0eb2838b2100050d8747b,
0xb3f2f6b33c3aca0e2c84001434f89dda10062e6ac0b8aaf2deab8bca822ea9e7a9a4ce3e93cbbb3f2f6b33c3aca0e2c84001434f89e5a0aae2dcc98bca802e29d3a9a4ce3e93cbbb3ff0eb2838b2100050d3e2756800293da7e4f29f53ba7c4ea9ed39b224feb37c3aca0e2c840027c2eecfc0527b20e9e48327d23c9dc8e275,
0xd1f2cf06cb310f47c84d1f80953ec4d9d34a32d13c1e03c4e291804a454e090d37a414dc8fd36a49487d4d2671f49e000a1b16620015a20062eaac4b9ab02e2abcb7aae2f2a0d3d00a4eed093cb414ead00bbb3fea69338fa4f2f6b33c3aca4e6c893facd00050d3e34300c5c55796f55c5e5409754f05cd3b753499c7d27977,
0xa4ce3e93c37acb0e2c85592ce762ae9d52b7146ad00014362cc41a325b41802084004422359078d521a06085817a3858a0c16121e8f909a3f012a7c1e27148c02522a704869bd20a6e47e9b524a43ea69338fa4f00050c01906414c55a2a624200208600441a350848144163408381041e35c85819a3657e0b95ea325720a95b,
0xa49487d4d2671f49e000a1b11006d1c0106d3981acd9b7d280dd897db94076c8fc09e0062850258422d2d0553485c8c55a2a0b1b241c0dc7b67b488b641e2d6c3caa802000015a231a626d3c5bcbb67c295511ac6766ad9e00747b45d7da1347e0254fa7c686d28cb44f0780f138a46012915382434de9053723f4da92521f53,
0x94362cd2c0106b3e81b4eab94196dfc58ccc4452dd058a45241bd65871642f2562bb2577eed592b259c002c3d9c35ed28ff4b01322917f3ac570001889ab6922de5db3e00050da79ad6909650500820c011088d341e349068d121a04c858122120468c15a82856487a3e4268fc04a9f0789c52300948a9c121a6f4829b91fa6d,
0xb1a62627cfdb4f6912c44d0a55446b19c9af6946ada4d9d24cd84d9464604cb0bd00400000da3d81214d14c2c4805cc41a3586232d28cb44f07801d1ec305e643d1f1454840254f83c4e291804a454e090d37a414dc8fd36a49487d4d2671f49e5e54227c6865ed6606f5961c590ab259ceb15c3b957cedd5e8a3569e1d65000,
0xb1a6272dc57b4f6902955117950961c8c34b32f1381eb166960f138a46012915382434de9053723f4da92521f53499c7d27a7c6865ed6606f5961c590ab259cec95dbb757a28d5a787594000a19ad698018b787b2ea180bb87a2e61e0b88779127823e1bf90e770360020d66edbc13570a51dc1946b687f6e0a12b7e83c50003,
0x9a714a6944e9a312f2dd05cb440f2cd014b13fc291a69ad698c59a59795089f1a183c4e3e1d653ac570eb95cbb1574ec95d9b156a5ed660716421bd65800ea450d23b4e6726ad7f1af525eed592b259c000d60a469a018ba8722de1c0bb87a2e61e0b887790475a439dc0d8008359d26fc511c1946b7482adfa0f14000c4fa08,
0x93f07691477a431dd54cca44f327540c78380020dcc593d0684ec1983b4825152124948650da7800ea4d241e317695131a834e48c02522a704869bd20a6e47e9b524a43ea69338fa4f00050da783889a6498a06d690456401c8b08724350020da752410742ec019bf8b16f8cd0baad72e6b58b8ad52deb50d70073562b8d48a6,
0x93b6a20ed2094548492521f534a443d1f21347fc7d2814369e0013eb786f4e29c71770d6d3daa808078015a513e280919a91bc8f818ac010b62056da21838280401c00120c0101b99921aaa085aa6212a962983f8900b01da41ea694887a3ee3e940a1b4f0009f5bc1770d6d3c1e00548c4eda88094829a91fa69280015238f4,
0xa52286d3c0027d6f0de9bf38a71c5dc35b4969ed540403c00b20da98dc41c022979784169659388720c012499ef42236d068d4212052cb125a565d28d95f82e579ad1ad64621189868ac43fe479ec8fe70d22009b24492c11104863c5ab1a968c61aa99940700041b9a248299486aa9216a9d1fa648b412a2c8488940c09e005,
0x82f8900b01da4188ec58a2a42ea694887a3ea2ebed09a3fe3e9408581983659aa98f3286d3c0027d6f0de9c31770d6d3c1e00562c91c9db5522160ce1b4630f1f83454e1da0013eb7a2ee1ad23839626d500293d0904ec1fc58345148cc8360020e4ca5521e8919a914106c4fc1ac4c6a0d2c8cd873a6c583983b48251521753,
0x90902923cf651b2bf05caf592248c4daa3563520e000837345168254590900ed20f534a443d1f21347fc7d280004fade9c51770d6d540403c00a4290724727ad589058f3c2d496ec8a0fcd1cc431e62353c763136a8d0d72d4b1ccc3cab4135f841c084152b6c443147d37960085b44306d2cca8380020dcccc5307f13c1cc4b,
0xb8a71c5dc35b4969ed540403c00ac5923b58008434109070350acbbc1d2d4c9c43b190eb24cf7909029214ec59624b05caf588234d68d63136a8d30cc0380020dcc5c5e09d1401f44d06a0ed20f534a443d1f71f4a00013eb7a700e38bb86b6920f00290a48e4fdaba594140208300442236c8681fa565d213973646211068d4,
0xb5a012915362434d69053523f4d292521800ea40f1231416b29650500820c011088db21a07e9597484e5cd9188441a3508481491e7b28d95f82e57ac9124626d51ab1a90700041b98b8b412e268362800149fb5727ad589db55076904a2a42ea694887a3e4268ff8fa502160660d96641e35e8f967286d3c0027d6f0de9c0386,
0x83b48311d8b14548450da7800ea40f11fb5d32b13c1d34a6a44f00293f06b130c7d531e5544779454844eda89416b3d4d2914369e0013eb786f4e29c71770d6d25a7b550100f002a46072915ae0482780162c1a627e9a2ae8fb28a908a1b4f001d49aa83c2745001ca436b60149ea6527e99ca2a42286d3c007520784e8a0241,
0x803603191810092f6d509136024cc804132c11ad388eb1a0f2c5036b4822b640f359c3e9230f2c983e7628edc863b5200e45843920ed2094548492521f534a401d1ec305e643d1f71f4a00013eb7d6f0de9bf380706e19c4b8a71ce54bb86b6be0041b98c072d6ea88ee07690400752692d541e13a28090daf2e5684b66a58e2,
0x90b54c42552b1a0f24e802c863bc4fc2713d09562c8ec5f35716cd434f3340d8008393415887fd5e1fd5687c5571ea0ed2094548401d1e90f47dc7d281416b3d4d2914369e0013eb832ee1b5873526acd681e00448c915b000106e6301cb5caa23bd22009486d791fb5d482d68a0b59276d4523b5862e1d241b530080001e9b2,
0x800e3c00c86b645f842c07107018000874136c60041b9a3072651aa122aba3eea90f1b207a52100991a20920b5a6425c09daa584a0781da4149290f8fa50282d67a9a52286d3c0027d7125dc36b4a47c0f123244006425b10000065ac0495883e06e0980c0000198700463641db08000065ac0495883e06e0980c20c01086aa8,
0x800074d181e355482da15213a6b490004a436ccd208ad8439b20436b152c54746b03b48292521f1f4a0505acf534a450da78004fadf4bb86d6948f81e00348c91083a116ce0041c99406e632a90f1aa23b80003a6940f1a4a436cc37508008a5e5d907a5e41a97505a5c85408109a3f001c799300800642db2961628be20c818,
0xb6a0020dcd18393295747dd521e290804a416d0d50915903d3234413212e34a46d20c010845b3a0f1b1484b4a0b4b30700d106008425b12456c00ed20a49487d4d2921347e435b2002000024ac4136c643d1f00747bc7d280004fadf5c1b892ee1b5a534661cc61a93566b48f81e004214919b480106e68c1c987aba3eaa70eb,
0xa1097e8566021998686e63a1d99888837acb0e2c84a1b4f2f6b33c3acaf76ac9e4ac5784b0ddf2c177ab01dd2bf76eaf5da2bc764aedd72b9758ae1d52b7000294d7b6c23b628ef34f33521c3cd571ec0013eb832ee1b523837634dac0294108c4ec1613d0604fc1dc5733f124c1c4b30d13cc994369e000a234a68cd11a9039,
0xd933db22cf158f3c7214ecc7d37b604df47b36b5fcdb47f38920cea58338b61cea86c0041adaf90f47c01d1ec4762dc7d281454840ed2097600c5e5427534a4e5065b8f18ee2c62b88186e1c5eb82170e045937f162dec51379138ddc4b37c6685d56b9735ac5c56a96f5a89f169ab15232bcfd4b13fd2cd014b74172e5064ba,
0x9fe148d35deac0774afddbabd764aedd8aba75cae5d62b80006b1b6922b207a5aa9a391a20aae8fc6425c21281e21001083b61634dac1b001072da923369216d9486b6400400004958826d8c02b1107a6011fad964e21dad9256ae4918f87e6a64818c875622189a290b61e16da19096261a18b87468e441a59199267c2cb9f1,
0xa07286d3ca2b70358db5deac076eaf5d8aba0000dc52b7362c50da79456e000223b72487d4db7000492dc5217536dc000a2b70483d4db7000076dbd2a9ac6da003a9b6e6020080000562243d1f00747ac805f809542c5053b1f174c685a31715cc4c4fb11133c7d299aa6726bdb64c04332fd0acba4212dd05cb440f2cd014b1,
0x9f9b8a862dfa0fb728145000314adcc4f9f7afe422578946865f037acb0e2c85592ce754adddeac076eaf5d8aba146ad0d636d88edc80027d06edd579008000014ab0032ab45d7dc136c684d1f90f47c01d1e80061ec518d320e3cdd00293d0904ec1f94106c4fc1ac58345148ccc4c316d5060b4e16cd2054cc04332e9084b4,
0x86b37552972b7826ad084a5b43f92b8fba3f6ba6b1b6bb757aac9672496e21bd6587164311db903b6deeb15c3aa56fd4db70000780e58dc878f827dbb93e6902a55829e96881cd636d762ae8005b814add9ba3150dcc8441b1b0f5c7d281765d51e8dbc81397234f3c873b81b00106b368c397337625ee24a638328cdf4a05b2,
0x8178305940400000a55a8bafb4268fc01954826d8c87a3e00e8f78fa500deb2c38b21564b39deac0358db5d72b90009f41c97761e27d23b14634de58a355184d3c5bb491553050bcbb41d2d50214369e515b81ac6daef5603b757aec55d000072285bc0b7976835a719cb7c51aab0f7704771230090d8009228e5486391208e3,
0xb7501000002956a2ebed09a3f00655209b6321e8f803a3de3e941230094863911fb5d48a395208e3a94b95a109495c7dd24b71076dbe23b72358db5d52b7ea6db80003c4fa5dd8789f628de80106d3d01ace0b892991fc33dc542cc4cb059024730061416028d50d29080095707e907036c81ba41e2dade89bdb64004357c10b,
0xd8422c1b4e5b4831d200375501e0c51bd24601291472a431c890471d4a5cad084a4ae3ee278018a56ed6e49fa3f6ba285bc0380020ddba86f5961c590a496e311db903b6de6b1b6baa56e28d5a2b259dd4db70000789f4bbb0f6f8dec084152ba418023100c24240e47c6ef07cb74860f4c69bc90b02f060b290d5f00e000837,
0xb7e6d4d4c5e34b160d1c50b451372fd0acb74172cd014b13fc515b81ac6daee95fbb2576eb95cbac5700001c8a56fa025238f048a395218e448238ea898ea94b95a48aa6842518a37a96a80e571f747ed741c00106edd6dc1406f8ded24b7188edc81db6f358db5d8aba754add592ceea6db80003c4fa5dd8789f6f872835002,
0xc941132304089e006295be8a16f050da79456e06b1b6bc5588ef5602b259c28d5a0000724e89e06d2eae002f9706505bc31c7c3751f8e08002f0de5bd9760d6dfd941710d45bc34c7e383204e506a0041b4e637d2816e501d8422d2d055179508de89bdb64001bd65871642ac9673b15746b1b6bae573e1d650004fa27cbb349,
0x93a2781b4b7b820a050002c6135c4fd8cb5d190d3c5bcc943d2ed06dcc29d6f8a33903e4e08ee4941112183c34a15f2d90409e006295be8a16f050da79456e00edb79ac6daf15623b757aac9673b257628d5a00006c0e49d13c0da5cdc080527e13ca08498c26ba2c9a46ba321aa8c299287a60a16b9853ae214c7207c9c41e7,
0x94369e515b803b6de6b1b6bc1584edd5eab259c5ed6606f5961c590a496e311db93b2576eb95cbac570ea95b8a3569e1d657536dc0001e27d706014a084927e1162c9a48aa679aa8c26a22e660a1697a846e214cb8051dc41e77087824607f9101ec4f00314adf450b78286d3ca2b70358db5deac0772af9592ce146ad000039,
0x971708134a00058ba6a89fb196b2319a78b798a8725da0db90536df1467187b9c11dc920216430772e0018b7b822e6e04bab800d800835b7f27a0d09d83389a635a4b7e2eedf1870e648c025228e5486391208e3a94b95a50af6f44ddbc1356842525b208b6c802da1fc95c7dc4f00314adf450b780700041bb752f2a111fb5d,
0x8002ec27c1c9782e04edc28518ca6c09d0056c23289eaab99a87d3d00aba054d3c9064ee415ca1f5afc6dca0aad27eab13aa7493022a3d8576ec4bed91f80d800835b7f2eecfdbc135b687f1bd137b6c800a1b4f28adc0d636dea6db9e4ac54e6c893facd564b3bc3aca0e2c8437acb75cae5d62b8754adc0027c13e0e523978,
0x9ee278e0248086358db5e0ac2564b380009f0721b49d17570c018b987c2ea204b787f912782469e770a51dc494cb82846e2a169782e6600c26a0679aa3178a8111a209a9607ec1b97c684252571f70d800835b7f6f04d6da1fc6f44dedb2002f6b31592ce772af9deac0358db41db6f0e2c8437acb75cae5d62b888edc9d52b7,
0x93b70a5c5c206c0041adbf97767ede09adb43f8de89bdb6401d4db717b5981bd65871642ac9673ae572eb15c0004f827c1ca472f0e2106cba16f6f8a334e630e08ee13c7032183c3461412c8ff8372f8d084a4ae3eeedd5e9ac6daac96703b6df11db93aa56eeb95c80013e0e43693a2e6e1c634c5438d60d55c829b1702638c,
0xbaa56e28d5a1ac6db11db903b6de0001e38c006295be8a16f028d5a00013c0e5c580948ee21228e5486391208e3070006a52e506e5f1a109495c7dd1fb5d2f2e253eb83492dc41db6f88edc8d636d754adfa9b6e0000f04fb8a0149ed41a795049dd40a755009cd9127f59be1d650004f85e5c4aaa278e08b70062e6e1cbab86,
0xb8c28adc0d636d77ab01dbabd762ae8000a171ca88d636d078e30000a571a018ba8812e61e0b886a2de1a6469e790e772409cb0d8008359b3712531c19466fa501bb12fb8a862dfa0fb72816d91f914000e3daea95e25052b736865f01b001072e2c4fb8a2f2e24bbb3f4fae0cbdacc0deb2c38b21564b39deac076eaf5d8aba,
0x800892e605d9ac6db2f9c98006a4e5c579ac6db2d9c9000694e58501ac6db2c9c880068ce544d1ac6db2c1c8000688e5109bba57e279c780097ce4d043b2576279c780096ce48ffbae572279c7800964e44fdbac570279c7800960e40018a571a28d5a0a171c0004f38f62ad546134f16ed24554c142f2ed074b540850da783c,
0x100a515b814173e50da793b7384fdcf13d73a001d00468aee6c0014173e0ee27b9a0004fdcf030896e640013d73a0b224b980004edce1a1078e31a939700115dcd997078e31a539600113dcd18a078e31a339500112dcc985078e31a2394]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 17) (rowVec 5 25) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 3) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 1) (rowVec 7 3) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 7) (by decide)
    7 lower_1

def wit7 : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [5, 6], Gate.mk GateOp.or [2, 7], Gate.mk GateOp.and [3, 8], Gate.mk GateOp.or [1, 9], Gate.mk GateOp.and [2, 4], Gate.mk GateOp.or [0, 11], Gate.mk GateOp.and [10, 12], Gate.mk GateOp.not [13]] 14

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit7, by simp [wit7, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_94740__k8

theorem PEqualNP.Outside.V_meta_94740__k8 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6933449741344943503925176714569144183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6933449741344943503925176714569144183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94740__k8.upper, PEqualNP.Outside.V_meta_94740__k8.lower_0⟩
