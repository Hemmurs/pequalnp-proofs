import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2425

variable {d : ℕ}

abbrev Cube (d : ℕ) := Fin d → Bool

def corr (a b : Bool) : ℤ := if a = b then 1 else -1

def face (i : Fin d) (v : Bool) (x : Cube d) : Cube d := Function.update x i v

def pairSum (i : Fin d) (f : Cube d → ℤ) (x : Cube d) : ℤ :=
  f (face i false x) + f (face i true x)

private theorem totalPair (i : Fin d) (f : Cube d → ℤ) :
    ∑ x, pairSum i f x = 2 * ∑ x, f x := by
  classical
  let e : Cube d ≃ Cube d :=
    { toFun := fun x => face i (!(x i)) x
      invFun := fun x => face i (!(x i)) x
      left_inv := by intro x; ext j; by_cases h : j = i <;> simp [face, h, Function.update]
      right_inv := by intro x; ext j; by_cases h : j = i <;> simp [face, h, Function.update] }
  have h (x : Cube d) : pairSum i f x = f x + f (e x) := by
    have same : face i (x i) x = x := Function.update_eq_self _ _
    cases h : x i <;> simp_all [pairSum, e, add_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib, e.sum_comp, two_mul]

private theorem zeroTerms {α : Type*} [Fintype α] (f : α → ℤ)
    (h : ∀ x, 0 ≤ f x) (s : ∑ x, f x = 0) (x : α) : f x = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp s x (Finset.mem_univ _)

private theorem zeroFace (i : Fin d) (f : Cube d → ℤ) (hs : ∑ x, f x = 0)
    (hn : ∀ x, 0 ≤ pairSum i f x) : ∀ x, pairSum i f x = 0 :=
  zeroTerms _ hn (by rw [totalPair, hs]; simp)

private theorem zeroSquare (i k : Fin d) (f : Cube d → ℤ) (hs : ∑ x, f x = 0)
    (hn : ∀ x, 0 ≤ pairSum i (pairSum k f) x) : ∀ x, pairSum i (pairSum k f) x = 0 :=
  zeroTerms _ hn (by rw [totalPair, totalPair, hs]; simp)

private theorem squareBits (f₀ f₁ g₀ g₁ : Bool) (hf : f₀ ≤ f₁) (hg : g₀ ≤ g₁) :
    let s := corr f₀ g₀ + corr f₁ true + corr true g₁ + corr true true
    0 ≤ s ∧ (s = 0 → f₀ = f₁) := by
  revert f₀ f₁ g₀ g₁
  decide +kernel

private theorem faceMono (i : Fin d) (x : Cube d) : face i false x ≤ face i true x := by
  intro k
  by_cases h : k = i <;> simp [face, Function.update, h]

private theorem rigidSquare (i k : Fin d) (hik : i ≠ k) (f g : Cube d → Bool)
    (mf : Monotone f) (mg : Monotone g)
    (fi : ∀ x, x i = true → f x = true) (gk : ∀ x, x k = true → g x = true)
    (hs : ∑ x, corr (f x) (g x) = 0) (x : Cube d) :
    f (face k false x) = f (face k true x) := by
  let l := fun x => corr (f x) (g x)
  let z := fun (a b : Bool) (x : Cube d) => face k b (face i a x)
  have sq (y : Cube d) : 0 ≤ pairSum i (pairSum k l) y ∧
      (pairSum i (pairSum k l) y = 0 → f (z false false y) = f (z false true y)) := by
    have gf (a : Bool) : g (z a true y) = true := gk _ (by simp [z, face])
    have ff (a : Bool) : f (z true a y) = true := fi _ (by simp [z, face, hik])
    have gm : z false false y ≤ z true false y := by
      intro j
      by_cases hj : j = k <;> by_cases hj' : j = i <;> simp [z, face, Function.update, *]
    change 0 ≤ corr (f (z false false y)) (g (z false false y)) +
        corr (f (z false true y)) (g (z false true y)) +
        (corr (f (z true false y)) (g (z true false y)) +
        corr (f (z true true y)) (g (z true true y))) ∧ _
    unfold pairSum l
    simpa only [z, gf, ff, add_assoc] using
      squareBits _ _ _ _ (mf (faceMono k (face i false y))) (mg gm)
  have eq := (sq x).2 (zeroSquare i k l hs (fun y => (sq y).1) x)
  cases h : x i with
  | false =>
    have same : face i false x = x := h ▸ Function.update_eq_self _ _
    simpa only [z, same] using eq
  | true => rw [fi _ (by simp [face, hik, h]), fi _ (by simp [face, hik, h])]

private theorem connect (f : Cube d → Bool) (x y : Cube d)
    (he : ∀ i, x i ≠ y i → ∀ z, f (face i false z) = f (face i true z)) : f x = f y := by
  classical
  have aux (s : Finset (Fin d)) : f (s.piecewise y x) = f x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert, ← ih]
      let z := s.piecewise y x
      have hh : z i = x i := by simp [z, hi]
      have self : face i (x i) z = z := hh ▸ Function.update_eq_self _ _
      change f (face i (y i) z) = f z
      apply Eq.trans _ (congrArg f self)
      cases hx : x i <;> cases hy : y i <;> first
        | rfl
        | exact he i (by simp [hx, hy]) z
        | exact (he i (by simp [hx, hy]) z).symm
  simpa using (aux Finset.univ).symm

def atom (i : Fin d) : Cube d := fun j => decide (j = i)

private theorem rigidity {R : Type*} [Fintype R] (F : R → Cube d → Bool)
    (mono : ∀ r, Monotone (F r))
    (bot : ∀ r, F r (fun _ => false) = false)
    (nonc : ∀ r, ∃ x y, F r x ≠ F r y)
    (sep : ∀ x y, x ≠ y → ∃ r, F r x ≠ F r y)
    (ort : ∀ r s, r ≠ s → ∑ x, corr (F r x) (F s x) = 0) :
    ∃ p : Fin d ≃ R, ∀ i x, F (p i) x = x i := by
  classical
  have hit (i : Fin d) : ∃ r, F r (atom i) = true := by
    obtain ⟨r,hr⟩ := sep (fun _ => false) (atom i) (by
      intro h; simpa [atom] using congrFun h i)
    exact ⟨r, by simpa [bot] using hr⟩
  choose p hp using hit
  have upper (i : Fin d) (r : R) (h : F r (atom i) = true) (x : Cube d) (hx : x i = true) :
      F r x = true := by
    have le : atom i ≤ x := by
      intro j; by_cases e : j = i <;> simp [atom, e, hx]
    exact le_antisymm (Bool.le_true _) (h ▸ mono r le)
  have uniq (i : Fin d) (r : R) (hr : F r (atom i) = true) : r = p i := by
    by_contra hn
    let f := fun x => corr (F r x) (F (p i) x)
    have hnneg (x) : 0 ≤ pairSum i f x := by
      have v : face i true x i = true := by simp [face]
      simp only [pairSum, f, upper i r hr _ v, upper i _ (hp i) _ v, corr]
      split <;> decide
    let z : Cube d := fun _ => false
    have h0 : face i false z = z := Function.update_eq_self _ _
    have h1 : face i true z i = true := by simp [face]
    have e := zeroFace i f (ort _ _ hn) hnneg z
    simp [pairSum, f, h0, upper i r hr _ h1, upper i _ (hp i) _ h1, corr, z, bot] at e
  have inj : Function.Injective p := by
    intro i k eq
    by_contra hk
    obtain ⟨r, hr⟩ := sep (atom i) (atom k) (by
      intro h; simpa [atom, hk] using congrFun h i)
    cases hi : F r (atom i) <;> cases hj : F r (atom k) <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true] 
    · have e := uniq k r hj
      exact Bool.noConfusion ((hi.symm.trans (by simpa [e, ← eq] using hp i)))
    · have e := uniq i r hi
      exact Bool.noConfusion ((hj.symm.trans (by simpa [e, eq] using hp k)))
  have proj (i : Fin d) (x : Cube d) : F (p i) x = x i := by
    cases h : x i with
    | true => exact upper i _ (hp i) _ h
    | false =>
      rw [← bot (p i)]
      apply connect
      intro k hk z
      have ne : i ≠ k := by rintro rfl; exact hk h
      exact rigidSquare i k ne _ _ (mono _) (mono _) (upper i _ (hp i))
        (upper k _ (hp k)) (ort _ _ (inj.ne ne)) z
  have surj : Function.Surjective p := by
    intro r
    by_contra! h
    obtain ⟨x,y,hn⟩ := nonc r
    apply hn
    apply connect
    intro i _ z
    let f := fun x => corr (F r x) (x i)
    have hs : ∑ x, f x = 0 := by simpa only [proj, f] using ort r (p i) (Ne.symm (h i))
    have bits (a b : Bool) (le : a ≤ b) : 0 ≤ corr a false + corr b true ∧
        (corr a false + corr b true = 0 → a = b) := by revert a b; decide +kernel
    have loc (w : Cube d) : 0 ≤ pairSum i f w ∧
        (pairSum i f w = 0 → F r (face i false w) = F r (face i true w)) := by
      simpa only [pairSum, f, face, Function.update_self] using
        bits _ _ (mono r (faceMono i w))
    exact (loc z).2 (zeroFace i f hs (fun w => (loc w).1) z)
  exact ⟨Equiv.ofBijective p ⟨inj,surj⟩, proj⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

noncomputable def lamp (p : ℕ) (i : Fin p) (S : Finset (Fin p)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)

noncomputable abbrev hot {p} (i : Fin p) := lamp p i Finset.univ

noncomputable def rows {n m} (A : Fin n → Fin m → Bool) (T : Finset (Fin n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  T.filter (fun i => ∃ j k, A i j ≠ A i k)

def Bank {n m d} (A : Fin n → Fin m → Bool) (T : Finset (Fin n)) (B : Fin m → Cube d) :=
  ∃ (H M : Circuit) (tap : Fin d → ℕ), Monotone2 H ∧ Monotone2 M ∧
    ReadsBack (n+m) H ∧ ReadsBack (n+d) M ∧ (∀ h, tap h < n+m+H.size) ∧
    M.output < n+d+M.size ∧
    (∀ j h, B j h = !((H.wires (List.replicate n false ++ hot j)).getD (tap h) false)) ∧
    ∀ i j, M.eval (hot i ++ List.ofFn (fun h =>
      !((H.wires (lamp n i (Finset.univ \ T) ++ hot j)).getD (tap h) false))) = A i j

private theorem appendLE {a b c e : List Bool} (hl : a.length = b.length)
    (hab : ∀ j, a.getD j false ≤ b.getD j false) (hce : ∀ j, c.getD j false ≤ e.getD j false)
    (j : ℕ) : (a ++ c).getD j false ≤ (b ++ e).getD j false := by
  by_cases hj : j < a.length
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (hl ▸ hj)]; exact hab _
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
    exact hce _

private theorem wireLE (C : Circuit) (hc : Monotone2 C) (u v : List Bool) (hl : u.length = v.length)
    (hv : ∀ j, u.getD j false ≤ v.getD j false) (j : ℕ) :
    (C.wires u).getD j false ≤ (C.wires v).getD j false := by
  unfold Circuit.wires
  have hop : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := fun g hg => by simpa using (hc g hg).1
  generalize C.gates = gs at hop ⊢
  induction gs generalizing u v with
  | nil => exact hv j
  | cons g gs ih =>
    simp only [List.foldl_cons]
    refine ih _ _ (by simpa using hl) ?_ (fun a ha => hop a (by simp [ha]))
    apply appendLE hl hv
    intro k
    cases k with
    | succ k => simp [List.getD]
    | zero =>
      simp only [List.getD_cons_zero, Bool.le_iff_imp]
      rcases hop g (by simp) with ho | ho
      · simp only [ho, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, id_eq]
        exact fun hp i hi => Bool.le_iff_imp.mp (hv i) (hp i hi)
      · simp only [ho, GateOp.eval, List.any_eq_true, List.mem_map, exists_exists_and_eq_and, id_eq]
        exact fun ⟨i, hi, hp⟩ => ⟨i, hi, Bool.le_iff_imp.mp (hv i) hp⟩

private theorem fnLE {x y : Cube d} (h : x ≤ y) (j : ℕ) :
    (List.ofFn x).getD j false ≤ (List.ofFn y).getD j false := by
  by_cases hj : j < d
  · rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getD_eq_getElem _ _ (by simpa using hj)]
    simpa only [List.getElem_ofFn] using h ⟨j,hj⟩
  · rw [List.getD_eq_default, List.getD_eq_default] <;> simp <;> omega

private theorem diffSum {m : ℕ} (f g : Fin m → Bool)
    (h : 2*(Finset.univ.filter (fun j => f j ≠ g j)).card = m) : ∑ j, corr (f j) (g j) = 0 := by
  classical
  have e (j) : corr (f j) (g j) = 1 - 2 * (if f j ≠ g j then 1 else 0 : ℤ) := by
    by_cases h : f j = g j <;> simp [corr, h]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

private theorem necessary {n d} (A : Fin n → Fin (2^d) → Bool) (T : Finset (Fin n))
    (sep : ∀ j k, j ≠ k → ∃ i ∈ T, A i j ≠ A i k)
    (dist : ∀ i ∈ rows A T, ∀ k ∈ rows A T, i ≠ k →
      2*(Finset.univ.filter (fun j => A i j ≠ A k j)).card = 2^d)
    (B : Fin (2^d) → Cube d) (hb : Bank A T B) :
    (∃ p : Fin d ≃ ↥(rows A T), ∀ j h, B j h = A (p h).val j) ∧
    ∃ u, ∀ i, A i u = true → ∀ k, A i k = true := by
  classical
  obtain ⟨H,M,tap,hH,hM,_,_,_,_,base,read⟩ := hb
  let C := fun i (j : Fin (2^d)) h => !((H.wires (lamp n i (Finset.univ \ T) ++ hot j)).getD (tap h) false)
  let D := fun (i : Fin n) (x : Cube d) => M.eval (hot i ++ List.ofFn x)
  have read' (i j) : D i (C i j) = A i j := read i j
  have dm (i) : Monotone (D i) := fun x y h => wireLE M hM _ _ (by simp)
    (appendLE rfl (fun _ => le_rfl) (fnLE h)) _
  have guarded (i) (hi : i ∈ T) (j) : C i j = B j := by
    have empty : lamp n i (Finset.univ \ T) = List.replicate n false := by
      apply List.ext_getElem <;> simp [lamp]
      aesop
    funext h
    simpa only [C, empty] using (base j h).symm
  have prot (i) (hi : i ∈ T) (j) : D i (B j) = A i j := guarded i hi j ▸ read' i j
  have inj : Function.Injective B := by
    intro j k eq
    by_contra h
    obtain ⟨i,hi,ne⟩ := sep j k h
    exact ne (by rw [← prot i hi j, ← prot i hi k, eq])
  have bij := (Fintype.bijective_iff_injective_and_card B).2
    ⟨inj, by simp [Cube]⟩
  let e := Equiv.ofBijective B bij
  have enc (x : Cube d) : B (e.symm x) = x := e.apply_symm_apply x
  let F := fun (r : ↥(rows A T)) => D r.val
  have mem (r : ↥(rows A T)) : r.val ∈ T ∧ ∃ j k, A r.val j ≠ A r.val k := by
    simpa [rows] using r.property
  have row (r : ↥(rows A T)) (j) : F r (B j) = A r.val j := prot _ (mem r).1 _
  have nonc (r : ↥(rows A T)) : ∃ x y, F r x ≠ F r y := by
    obtain ⟨j,k,h⟩ := (mem r).2
    exact ⟨B j,B k,by simpa only [row] using h⟩
  have low (r : ↥(rows A T)) : F r (fun _ => false) = false := by
    by_contra! h
    have all (x : Cube d) : F r x = true := Bool.le_iff_imp.mp
      (dm r.val (show (fun _ => false) ≤ x from fun _ => Bool.false_le _)) (by simpa using h)
    obtain ⟨x,y,hxy⟩ := nonc r
    exact hxy ((all x).trans (all y).symm)
  have split (x y : Cube d) (h : x ≠ y) : ∃ r, F r x ≠ F r y := by
    obtain ⟨i,hi,hd⟩ := sep _ _ (e.symm.injective.ne h)
    let r : ↥(rows A T) := ⟨i, by
      simp only [rows, Finset.mem_filter]
      exact ⟨hi,_,_,hd⟩⟩
    exact ⟨r, by rw [← enc x, ← enc y, row, row]; exact hd⟩
  have ort (r s : ↥(rows A T)) (h : r ≠ s) : ∑ x, corr (F r x) (F s x) = 0 := by
    rw [← e.sum_comp]
    simpa only [e, Equiv.ofBijective_apply, row] using
      diffSum _ _ (dist _ r.property _ s.property (Subtype.val_injective.ne h))
  obtain ⟨p,hp⟩ := rigidity F (fun r => dm r.val) low nonc split ort
  refine ⟨⟨p,fun j h => (hp h (B j)).symm.trans (row _ _)⟩, e.symm (fun _ => false), ?_⟩
  intro i hi k
  apply Bool.le_iff_imp.mp _ hi
  rw [← read' i _, ← read' i k]
  apply dm
  intro h
  have le := wireLE H hH (List.replicate n false ++ hot (e.symm (fun _ => false)))
    (lamp n i (Finset.univ \ T) ++ hot (e.symm (fun _ => false))) (by simp [lamp])
    (appendLE (by simp [lamp]) (fun j => by by_cases h : j < n <;> simp [List.getD, h])
      (fun _ => le_rfl)) (tap h)
  have eq := (base (e.symm (fun _ => false)) h).symm.trans (congrFun (enc (fun _ => false)) h)
  have ht : (H.wires (List.replicate n false ++ hot (e.symm (fun _ => false)))).getD (tap h) false = true :=
    by simpa using eq
  have he := Bool.le_iff_imp.mp le ht
  change (!((H.wires _).getD (tap h) false)) ≤ _
  rw [he]
  exact Bool.false_le _

private theorem wireShape (C : Circuit) (x : List Bool) :
    ∃ t, C.wires x = x ++ t ∧ t.length = C.size := by
  unfold Circuit.wires Circuit.size
  induction C.gates generalizing x with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨t,ht,hl⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    exact ⟨_ :: t, by simpa [List.foldl_cons, List.append_assoc] using ht, by simp [hl]⟩

private def Stored {I : Type} (b : ℕ) (X : I → List Bool) (C : Circuit) (p : I → Prop) :=
  ∃ w < b + C.size, ∀ x, (C.wires (X x)).getD w false = true ↔ p x

private theorem synthesis {I : Type} [Fintype I] (b : ℕ) (X : I → List Bool)
    (hl : ∀ x, (X x).length = b) :
    ∃ C : Circuit, Monotone2 C ∧ ReadsBack b C ∧ ∀ p : I → Prop,
      (∀ x y, p x → ¬p y → ∃ w < b, (X x).getD w false = true ∧ (X y).getD w false = false) →
      Stored b X C p := by
  classical
  let ok := fun (S : Finset (I → Prop)) => ∃ C : Circuit, Monotone2 C ∧ ReadsBack b C ∧
    ∀ f ∈ S, Stored b X C f
  let choices := Finset.univ.filter ok
  have h0 : ∅ ∈ choices := Finset.mem_filter.mpr ⟨by simp, ⟨⟨[],0⟩,by simp [Monotone2],
    by simp [ReadsBack],by simp⟩⟩
  obtain ⟨S,hS,hm⟩ := choices.exists_max_image Finset.card ⟨_,h0⟩
  obtain ⟨C,mono,back,stored⟩ := (Finset.mem_filter.mp hS).2
  have incl (f : I → Prop) (hf : ok (insert f S)) : f ∈ S := by
    by_contra h
    have le := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
    simp [Finset.card_insert_of_notMem h] at le
  have inp (w : ℕ) (hw : w < b) : (fun x => (X x).getD w false = true) ∈ S := by
    apply incl
    refine ⟨C,mono,back,?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hh
    · refine ⟨w,by omega,fun x => ?_⟩
      obtain ⟨t,ht,_⟩ := wireShape C (X x)
      rw [ht,List.getD_append _ _ _ _ (by simpa [hl] using hw)]
    · exact stored _ hh
  have gate (g : Gate) (hg : g.op = .and ∨ g.op = .or) (fan : g.inputs.length ≤ 2)
      (valid : ∀ i ∈ g.inputs, i < b + C.size) :
      (fun x => g.op.eval (g.inputs.map fun i => (C.wires (X x)).getD i false) = true) ∈ S := by
    apply incl
    let E : Circuit := ⟨C.gates ++ [g],0⟩
    have ev (x) : E.wires (X x) = C.wires (X x) ++
        [g.op.eval (g.inputs.map fun i => (C.wires (X x)).getD i false)] := by
      simp [E, Circuit.wires, List.foldl_append]
    have len (x) : (C.wires (X x)).length = b + C.size := by
      obtain ⟨t,ht,hh⟩ := wireShape C (X x); simp [ht,hl,hh]
    have size : E.size = C.size + 1 := by simp [E,Circuit.size]
    refine ⟨E,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact mono _ h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨by simpa using hg,fan⟩
    · intro j hj i hi
      change i ∈ ((C.gates ++ [g]).getD j ⟨.or,[]⟩).inputs at hi
      by_cases h : j < C.gates.length
      · rw [List.getD_append _ _ _ _ h] at hi; exact back _ h _ hi
      · have eq : j = C.gates.length := by
          change j = C.size
          change j < E.size at hj
          change ¬ j < C.size at h
          omega
        subst j
        rw [List.getD_append_right _ _ _ _ le_rfl] at hi
        exact valid _ (by simpa using hi)
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | h
      · exact ⟨b+C.size,by omega,fun x => by
          rw [ev,List.getD_append_right _ _ _ _ (by rw [len])]; simp [len]⟩
      · obtain ⟨w,hw,hf⟩ := stored f h
        exact ⟨w,by omega,fun x => by rw [ev,List.getD_append _ _ _ _ (by simpa [len] using hw)]; exact hf x⟩
  have tt : (fun _ => True) ∈ S := by
    simpa [GateOp.eval] using gate ⟨.and,[]⟩ (Or.inl rfl) (by decide) (by simp)
  have ff : (fun _ => False) ∈ S := by
    simpa [GateOp.eval] using gate ⟨.or,[]⟩ (Or.inr rfl) (by decide) (by simp)
  have both {p q : I → Prop} (hp : p ∈ S) (hq : q ∈ S) :
      (fun x => p x ∧ q x) ∈ S ∧ (fun x => p x ∨ q x) ∈ S := by
    obtain ⟨v,hv,ev⟩ := stored _ hp
    obtain ⟨w,hw,ew⟩ := stored _ hq
    simp only [List.getD] at ev ew
    constructor
    · simpa [GateOp.eval,ev,ew] using gate ⟨.and,[v,w]⟩ (Or.inl rfl) (by simp) (by simpa using And.intro hv hw)
    · simpa [GateOp.eval,ev,ew] using gate ⟨.or,[v,w]⟩ (Or.inr rfl) (by simp) (by simpa using And.intro hv hw)
  have folds {J : Type} (s : Finset J) (f : J → I → Prop) (hf : ∀ j ∈ s, f j ∈ S) :
      (fun x => ∀ j ∈ s, f j x) ∈ S ∧ (fun x => ∃ j ∈ s, f j x) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa using And.intro tt ff
    | insert a s h ih =>
      obtain ⟨u,v⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have ha := hf a (Finset.mem_insert_self ..)
      simpa only [Finset.forall_mem_insert,Finset.exists_mem_insert] using
        And.intro (both ha u).1 (both ha v).2
  refine ⟨C,mono,back,fun p sep => stored _ ?_⟩
  let term := fun (a x : I) => ∀ j ∈ (Finset.range b).filter (fun j => (X a).getD j false = true),
    (X x).getD j false = true
  have terms (a) : term a ∈ S := (folds _ _ (fun j hj => inp j (Finset.mem_range.mp
    (Finset.mem_filter.mp hj).1))).1
  have full := (folds (Finset.univ.filter p) term (fun a _ => terms a)).2
  convert full using 1
  funext x
  apply propext
  constructor
  · exact fun hx => ⟨x,by simp [hx],fun j hj => (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨a,ha,h⟩
    by_contra hn
    obtain ⟨w,hw,ht,hf⟩ := sep a x (Finset.mem_filter.mp ha).2 hn
    exact Bool.noConfusion (hf.symm.trans (h w (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw,ht⟩)))

private theorem atFn {p} (f : Fin p → Bool) (i : Fin p) : (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem front {p} (f : Fin p → Bool) (L : List Bool) (i : Fin p) :
    (List.ofFn f ++ L).getD i.val false = f i := by
  rw [List.getD_append _ _ _ _ (by simp),atFn]

private theorem rear {p b} (L : List Bool) (hl : L.length = b) (f : Fin p → Bool) (i : Fin p) :
    (L ++ List.ofFn f).getD (b+i.val) false = f i := by
  rw [List.getD_append_right _ _ _ _ (by omega),hl,Nat.add_sub_cancel_left,atFn]

private theorem eqBool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem sufficient {n d} (A : Fin n → Fin (2^d) → Bool) (T : Finset (Fin n))
    (sep : ∀ j k, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) (card : (rows A T).card = d)
    (u : Fin (2^d)) (hu : ∀ i, A i u = true → ∀ k, A i k = true) :
    ∃ B : Fin (2^d) → Cube d, Bank A T B := by
  classical
  let m := 2^d
  let p : Fin d ≃ ↥(rows A T) := Fintype.equivOfCardEq (by simpa using card.symm)
  let B : Fin m → Cube d := fun j h => A (p h).val j
  have inRows (i) (ht : i ∈ T) {j k} (ne : A i j ≠ A i k) : i ∈ rows A T := by
    simp only [rows,Finset.mem_filter]
    exact ⟨ht,j,k,ne⟩
  have zero (h) : B u h = false := by
    obtain ⟨_,j,k,ne⟩ : (p h).val ∈ T ∧ ∃ j k, A (p h).val j ≠ A (p h).val k := by
      simpa [rows] using (p h).property
    cases e : A (p h).val u with
    | false => exact e
    | true => exact (ne ((hu _ e j).trans (hu _ e k).symm)).elim
  have nz (j : Fin m) (ne : j ≠ u) : ∃ h, B j h = true := by
    obtain ⟨i,ht,hne⟩ := sep j u ne
    let r : ↥(rows A T) := ⟨i,inRows i ht hne⟩
    let h := p.symm r
    have he : (p h).val = i := congrArg Subtype.val (p.apply_symm_apply r)
    have a : A i u = false := by simpa only [B,he] using zero h
    exact ⟨h,by simpa [B,he,a] using hne⟩
  let mark := fun (o : Option (Fin n)) => List.ofFn fun i : Fin n => decide (o = some i)
  let tag := fun (i : Fin n) => if i ∈ T then none else some i
  let cut := fun (o : Option (Fin n)) (j : Fin m) (h : Fin d) =>
    match o with
    | none => B j h
    | some i => B j h && A i j
  have mark0 : mark none = List.replicate n false := by
    apply List.ext_getElem <;> simp [mark]
  have markI (i) : mark (tag i) = lamp n i (Finset.univ \ T) := by
    apply List.ext_getElem
    · simp [mark,lamp]
    · intro j hj _
      have hj' : j < n := by simpa [mark] using hj
      by_cases e : i = ⟨j,hj'⟩ <;> by_cases ht : i ∈ T <;> simp_all [mark,lamp,tag]
  let X := fun (s : Option (Fin n) × Fin m) => mark s.1 ++ hot s.2
  obtain ⟨H,hH,bH,gen⟩ := synthesis (n+m) X (by simp [X,mark,hot,lamp])
  have tapEx (h) : Stored (n+m) X H (fun s => cut s.1 s.2 h = false) := by
    apply gen
    rintro ⟨o,j⟩ ⟨o',k⟩ ha hb
    change cut o j h = false at ha
    change ¬cut o' k h = false at hb
    by_cases jk : j = k
    · subst k
      cases o with
      | none =>
        cases o' <;> simp_all [cut]
      | some i =>
        have ne : o' ≠ some i := by rintro rfl; exact hb ha
        refine ⟨i.val,lt_of_lt_of_le i.isLt (Nat.le_add_right ..),?_,?_⟩ <;>
          simp only [X,mark,front] <;> simp [ne]
    · refine ⟨n+j.val, by have := j.isLt; omega, ?_, ?_⟩ <;>
        simp only [X,hot,lamp,rear _ (show (mark _).length = n by simp [mark])] <;> simp [Ne.symm jk]
  choose tap bound tapVal using tapEx
  have sig (o) (j) (h) : (!((H.wires (mark o ++ hot j)).getD (tap h) false)) = cut o j h := by
    have he := tapVal h (o,j)
    change (H.wires (mark o ++ hot j)).getD (tap h) false = true ↔ cut o j h = false at he
    cases hw : (H.wires (mark o ++ hot j)).getD (tap h) false <;> cases hc : cut o j h <;> simp_all
  let Y := fun (s : Fin n × Fin m) => hot s.1 ++ List.ofFn (cut (tag s.1) s.2)
  obtain ⟨M,hM,bM,genM⟩ := synthesis (n+d) Y (by simp [Y,hot,lamp])
  have output : Stored (n+d) Y M (fun s => A s.1 s.2 = true) := by
    apply genM
    rintro ⟨i,j⟩ ⟨r,k⟩ ha hb
    change A i j = true at ha
    change ¬A r k = true at hb
    by_cases ir : i = r
    · subst r
      have hf : A i k = false := by simpa using hb
      suffices ex : ∃ h, cut (tag i) j h = true ∧ cut (tag i) k h = false by
        obtain ⟨h,hh,hk⟩ := ex
        refine ⟨n+h.val,by have := h.isLt; omega,?_,?_⟩ <;>
          simpa only [Y,rear _ (show (hot i).length = n by simp [hot,lamp])] 
      by_cases ht : i ∈ T
      · let r : ↥(rows A T) := ⟨i,inRows i ht (j := j) (k := k) (by rw [ha,hf]; decide)⟩
        have he : (p (p.symm r)).val = i := congrArg Subtype.val (p.apply_symm_apply r)
        exact ⟨p.symm r,by simp [tag,ht,cut,B,r,ha,hf]⟩
      · have ju : j ≠ u := by rintro rfl; exact hb (hu i ha k)
        obtain ⟨h,hh⟩ := nz j ju
        exact ⟨h,by simp [tag,ht,cut,hh,ha,hf]⟩
    · refine ⟨i.val,by have := i.isLt; omega,?_,?_⟩ <;>
        simp only [Y,hot,lamp,front] <;> simp [Ne.symm ir]
  obtain ⟨out,hout,ev⟩ := output
  refine ⟨B,H,⟨M.gates,out⟩,tap,hH,hM,bH,bM,bound,hout,?_,?_⟩
  · intro j h
    simpa only [mark0,cut] using (sig none j h).symm
  · intro i j
    have eq : (fun h => !((H.wires (lamp n i (Finset.univ \ T) ++ hot j)).getD (tap h) false))
        = cut (tag i) j := by funext h; rw [← markI]; exact sig _ _ _
    rw [eq]
    exact eqBool (ev (i,j))


theorem bankIff {n d} (A : Fin n → Fin (2^d) → Bool) (T : Finset (Fin n))
    (sep : ∀ j k, j ≠ k → ∃ i ∈ T, A i j ≠ A i k)
    (dist : ∀ i ∈ rows A T, ∀ k ∈ rows A T, i ≠ k →
      2*(Finset.univ.filter (fun j => A i j ≠ A k j)).card = 2^d) :
    (∃ B : Fin (2^d) → Cube d, Bank A T B) ↔
      (rows A T).card = d ∧ ∃ u, ∀ i, A i u = true → ∀ k, A i k = true := by
  constructor
  · rintro ⟨B, hb⟩
    obtain ⟨⟨p, _⟩, hu⟩ := necessary A T sep dist B hb
    exact ⟨by simpa using (Fintype.card_congr p).symm, hu⟩
  · rintro ⟨hc, u, hu⟩
    exact sufficient A T sep hc u hu

theorem circIff {n d} (A : Fin n → Fin (2^d) → Bool) (T : Finset (Fin n)) :
    (∃ (H M : Circuit) (tap : Fin d → ℕ), Monotone2 H ∧ Monotone2 M ∧
      ReadsBack (n+2^d) H ∧ ReadsBack (n+d) M ∧ (∀ h, tap h < n+2^d+H.size) ∧
      M.output < n+d+M.size ∧
      ∀ i j, M.eval (hot i ++ List.ofFn (fun h =>
        !((H.wires (lamp n i (Finset.univ \ T) ++ hot j)).getD (tap h) false))) = A i j) ↔
    ∃ B : Fin (2^d) → Cube d, Bank A T B := by
  constructor
  · rintro ⟨H, M, tap, a1, a2, a3, a4, a5, a6, a7⟩
    exact ⟨fun j h => !((H.wires (List.replicate n false ++ hot j)).getD (tap h) false),
      H, M, tap, a1, a2, a3, a4, a5, a6, fun j h => rfl, a7⟩
  · rintro ⟨B, H, M, tap, a1, a2, a3, a4, a5, a6, _, a7⟩
    exact ⟨H, M, tap, a1, a2, a3, a4, a5, a6, a7⟩

end PEqualNP.Outside.L_lib_2425


namespace PEqualNP.Outside.L_lib_2425B

open Matrix

theorem z2 : ∀ t : ZMod 2, t + t = 0 := by decide

theorem vv {d : ℕ} (x : Fin d → ZMod 2) : x + x = 0 := by
  funext k; exact z2 _

theorem eqOfAdd {d : ℕ} {x y : Fin d → ZMod 2} (h : x + y = 0) : x = y := by
  funext k
  have := congrFun h k
  simp only [Pi.add_apply, Pi.zero_apply] at this
  revert this; generalize x k = a; generalize y k = b; revert a b; decide

theorem half {d : ℕ} (z : Fin d → ZMod 2) (hz : z ≠ 0) (b : ZMod 2) :
    2 * (Finset.univ.filter (fun y : Fin d → ZMod 2 => z ⬝ᵥ y = b)).card = 2^d := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
    by_contra! h; exact hz (funext h)
  have za : z a = 1 := by revert ha; generalize z a = t; revert t; decide
  have ze : z ⬝ᵥ Pi.single a 1 = 1 := by rw [dotProduct_single, za, mul_one]
  have flip : (Finset.univ.filter (fun y : Fin d → ZMod 2 => z ⬝ᵥ y = b)).card =
      (Finset.univ.filter (fun y : Fin d → ZMod 2 => ¬ z ⬝ᵥ y = b)).card := by
    apply Finset.card_nbij' (fun y => y + Pi.single a 1) (fun y => y + Pi.single a 1)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      rw [dotProduct_add, hy, ze]; exact (by decide : ∀ t : ZMod 2, ¬ t + 1 = t) b
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      rw [dotProduct_add, ze]; revert hy; generalize z ⬝ᵥ y = t; revert t b; decide
    · intro y _; simp only [add_assoc, vv, add_zero]
    · intro y _; simp only [add_assoc, vv, add_zero]
  have tot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun y : Fin d → ZMod 2 => z ⬝ᵥ y = b)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← flip] at tot
  omega

theorem boolNe {p q : Bool} {a b : ZMod 2} (hp : p = true ↔ a = 1) (hq : q = true ↔ b = 1) :
    p ≠ q ↔ a + b = 1 := by
  have c2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases c2 a with rfl | rfl <;> rcases c2 b with rfl | rfl <;>
    cases p <;> cases q <;> simp_all <;> decide

/-- separation by the live rows, in vector form -/
theorem sepIff {ι : Type*} {e : ℕ} (L : Finset ι) (x : ι → Fin (e+1) → ZMod 2)
    (hL : L.card = e+1) (R : (Fin (e+1) → ZMod 2) → ZMod 2) :
    (∀ y y', y ≠ y' → ∃ i ∈ L, x i ⬝ᵥ (y + y') + R y + R y' = 1) ↔
    ∃ (h : Fin (e+1) → ZMod 2) (c : ZMod 2), h ≠ 0 ∧ (∀ i ∈ L, x i ⬝ᵥ h = c) ∧
      (∀ z, (∀ i ∈ L, ∀ k ∈ L, (x i + x k) ⬝ᵥ z = 0) → z = 0 ∨ z = h) ∧
      ∀ y, R (y+h) + R y = 1 + c := by
  classical
  obtain ⟨i0, hi0⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
  have W (z) : (∀ i ∈ L, ∀ k ∈ L, (x i + x k) ⬝ᵥ z = 0) ↔ ∀ k ∈ L, x k ⬝ᵥ z = x i0 ⬝ᵥ z := by
    constructor
    · intro H k hk
      have := H k hk i0 hi0
      rw [add_dotProduct] at this
      revert this; generalize x k ⬝ᵥ z = a; generalize x i0 ⬝ᵥ z = b; revert a b; decide
    · intro H i hi k hk
      rw [add_dotProduct, H i hi, H k hk, z2]
  constructor
  · intro S
    let φ : (Fin (e+1) → ZMod 2) → ({k // k ∈ L.erase i0} → ZMod 2) :=
      fun z k => (x i0 + x k.val) ⬝ᵥ z
    obtain ⟨z1, z2', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe,
        Finset.card_erase_of_mem hi0, hL, Nat.add_sub_cancel]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    have key (z) (hz : z ≠ 0) (hw : ∀ k ∈ L, x k ⬝ᵥ z = x i0 ⬝ᵥ z) (y) :
        R (y + z) + R y = 1 + x i0 ⬝ᵥ z := by
      obtain ⟨i, hi, hv⟩ := S y (y + z) (by
        intro h; apply hz
        have : y + (y + z) = z := by rw [← add_assoc, vv, zero_add]
        rw [← this, ← h, vv])
      have : y + (y + z) = z := by rw [← add_assoc, vv, zero_add]
      rw [this, hw i hi] at hv
      revert hv; generalize R (y+z) = a; generalize R y = b; generalize x i0 ⬝ᵥ z = c
      revert a b c; decide
    obtain ⟨h, hdef⟩ : ∃ h, h = z1 + z2' := ⟨_, rfl⟩
    have hh : h ≠ 0 := fun h0 => hne (eqOfAdd (hdef ▸ h0))
    have hw : ∀ k ∈ L, x k ⬝ᵥ h = x i0 ⬝ᵥ h := by
      intro k hk
      by_cases e : k = i0
      · rw [e]
      · have := congrFun heq ⟨k, Finset.mem_erase.mpr ⟨e, hk⟩⟩
        simp only [φ] at this
        have h2 : (x i0 + x k) ⬝ᵥ h = 0 := by
          simp only [hdef, dotProduct_add, this, z2]
        rw [add_dotProduct] at h2
        revert h2; generalize x k ⬝ᵥ h = a; generalize x i0 ⬝ᵥ h = b; revert a b; decide
    refine ⟨h, x i0 ⬝ᵥ h, hh, hw, ?_, key h hh hw⟩
    intro z hz
    rw [W] at hz
    by_contra! hn
    obtain ⟨n0, nh⟩ := hn
    have hz' : z + h ≠ 0 := fun h0 => nh (eqOfAdd h0)
    have hw' : ∀ k ∈ L, x k ⬝ᵥ (z + h) = x i0 ⬝ᵥ (z + h) := by
      intro k hk; rw [dotProduct_add, dotProduct_add, hz k hk, hw k hk]
    have a1 := key _ hz' hw' 0
    have a2 := key h hh hw (0 + z)
    have a3 := key z n0 hz 0
    rw [dotProduct_add] at a1
    have e1 : (0 : Fin (e+1) → ZMod 2) + (z + h) = 0 + z + h := by rw [add_assoc]
    rw [e1] at a1
    revert a1 a2 a3
    generalize R (0 + z + h) = p; generalize R (0 + z) = q; generalize R 0 = r
    generalize x i0 ⬝ᵥ z = s; generalize x i0 ⬝ᵥ h = t
    revert p q r s t; decide
  · rintro ⟨h, c, hh, hc, hW, hR⟩ y y' hne
    by_contra! H
    have H0 : ∀ i ∈ L, x i ⬝ᵥ (y + y') = R y + R y' := by
      intro i hi
      have := H i hi
      revert this; generalize x i ⬝ᵥ (y + y') = a; generalize R y = b; generalize R y' = c
      revert a b c; decide
    have hz : ∀ i ∈ L, ∀ k ∈ L, (x i + x k) ⬝ᵥ (y + y') = 0 := by
      intro i hi k hk; rw [add_dotProduct, H0 i hi, H0 k hk, z2]
    rcases hW _ hz with h0 | h1
    · exact hne (eqOfAdd h0)
    · have hcv : c = R y + R y' := by rw [← hc i0 hi0, ← h1, H0 i0 hi0]
      have := hR y'
      have e1 : y' + h = y := by
        rw [← h1, add_comm y y', ← add_assoc, vv, zero_add]
      rw [e1, hcv] at this
      revert this; generalize R y = a; generalize R y' = b; revert a b; decide

theorem kerIff {e : ℕ} (h : Fin (e+1) → ZMod 2) (hh : h ≠ 0) (w : Fin e → Fin (e+1) → ZMod 2)
    (hw : ∀ k, w k ⬝ᵥ h = 0) :
    (∀ z, (∀ k, w k ⬝ᵥ z = 0) → z = 0 ∨ z = h) ↔ LinearIndependent (ZMod 2) w := by
  classical
  let M : Matrix (Fin e) (Fin (e+1)) (ZMod 2) := Matrix.of w
  have hk : ∀ z, z ∈ LinearMap.ker M.mulVecLin ↔ ∀ k, w k ⬝ᵥ z = 0 := by
    intro z
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
    rfl
  have rn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hr : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) :=
    Matrix.rank_eq_finrank_span_row M
  rw [Module.finrank_fin_fun, hr] at rn
  have cardK : (Finset.univ.filter (fun z => ∀ k, w k ⬝ᵥ z = 0)).card =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    have e1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
    rw [ZMod.card] at e1
    rw [← e1, Fintype.card_subtype]
    congr 1; ext z; simp [hk]
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank]
  have pair : ({0, h} : Finset (Fin (e+1) → ZMod 2)).card = 2 := Finset.card_pair (Ne.symm hh)
  have sub : ({0, h} : Finset (Fin (e+1) → ZMod 2)) ⊆
      Finset.univ.filter (fun z => ∀ k, w k ⬝ᵥ z = 0) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hw]
  constructor
  · intro H
    have eq : Finset.univ.filter (fun z => ∀ k, w k ⬝ᵥ z = 0) = {0, h} := by
      apply (Finset.eq_of_subset_of_card_le sub _).symm
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simpa using H z hz
    rw [eq, pair] at cardK
    have : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 1 :=
      Nat.pow_right_injective (le_refl 2) (by simpa using cardK.symm)
    omega
  · intro H z hz
    have f1 : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 1 := by omega
    have c2 : (Finset.univ.filter (fun z => ∀ k, w k ⬝ᵥ z = 0)).card =
        ({0, h} : Finset (Fin (e+1) → ZMod 2)).card := by rw [cardK, f1, pow_one, pair]
    have eq := Finset.eq_of_subset_of_card_le sub (le_of_eq c2)
    have : z ∈ Finset.univ.filter (fun z => ∀ k, w k ⬝ᵥ z = 0) := by simpa using hz
    rw [← eq] at this
    simpa using this

open Classical in
theorem liCount {e : ℕ} (h : Fin (e+1) → ZMod 2) (hh : h ≠ 0) : ∀ k ≤ e,
    (Finset.univ.filter (fun w : Fin k → Fin (e+1) → ZMod 2 =>
      (∀ i, w i ⬝ᵥ h = 0) ∧ LinearIndependent (ZMod 2) w)).card =
      ∏ i ∈ Finset.range k, (2^e - 2^i) := by
  classical
  have hyp : 2 * (Finset.univ.filter (fun y : Fin (e+1) → ZMod 2 => h ⬝ᵥ y = 0)).card = 2^(e+1) :=
    half h hh 0
  have hyp' : (Finset.univ.filter (fun y : Fin (e+1) → ZMod 2 => y ⬝ᵥ h = 0)).card = 2^e := by
    simp only [dotProduct_comm _ h]; rw [pow_succ] at hyp; omega
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.prod_range_zero, Finset.card_eq_one]
    refine ⟨fun i => i.elim0, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; exact ⟨fun i => i.elim0, linearIndependent_empty_type⟩
  | succ k ih =>
    intro hk
    rw [Finset.prod_range_succ, ← ih (by omega)]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (k+1) → Fin (e+1) → ZMod 2 => Fin.tail g)
      (t := Finset.univ.filter (fun w : Fin k → Fin (e+1) → ZMod 2 =>
        (∀ i, w i ⬝ᵥ h = 0) ∧ LinearIndependent (ZMod 2) w))]
    · rw [Finset.card_eq_sum_ones (Finset.filter _ _), Finset.sum_mul, one_mul]
      apply Finset.sum_congr rfl
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      let S := Submodule.span (ZMod 2) (Set.range w)
      have cS : (Finset.univ.filter (fun x => x ∈ S)).card = 2^k := by
        have e1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
        rw [ZMod.card, finrank_span_eq_card hw.2, Fintype.card_fin] at e1
        rw [← e1, Fintype.card_subtype]
      have sub : Finset.univ.filter (fun x => x ∈ S) ⊆
          Finset.univ.filter (fun y : Fin (e+1) → ZMod 2 => y ⬝ᵥ h = 0) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ h = 0) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩; exact hw.1 i
        · simp
        · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
        · intro a b _ hb; rw [smul_dotProduct, hb, smul_zero]
      have fib : ((Finset.univ.filter (fun g : Fin (k+1) → Fin (e+1) → ZMod 2 =>
            (∀ i, g i ⬝ᵥ h = 0) ∧ LinearIndependent (ZMod 2) g)).filter (fun g => Fin.tail g = w)).card =
          ((Finset.univ.filter (fun y : Fin (e+1) → ZMod 2 => y ⬝ᵥ h = 0)) \ Finset.univ.filter (fun x => x ∈ S)).card := by
        apply Finset.card_nbij' (fun g => g 0)
          (fun x => (Fin.cons x w : Fin (k+1) → Fin (e+1) → ZMod 2))
        · intro g hg
          simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at hg ⊢
          obtain ⟨⟨h1, h2⟩, h3⟩ := hg
          refine ⟨h1 0, ?_⟩
          rw [← Fin.cons_self_tail g, h3, linearIndependent_finCons] at h2
          simpa [Fin.cons_zero] using h2.2
        · intro x hx
          simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at hx ⊢
          obtain ⟨h1, h2⟩ := hx
          refine ⟨⟨?_, ?_⟩, Fin.tail_cons _ _⟩
          · intro i; refine Fin.cases ?_ (fun i => ?_) i
            · simpa using h1
            · simpa using hw.1 i
          · rw [linearIndependent_finCons]; exact ⟨hw.2, h2⟩
        · intro g hg
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg
          rw [← hg.2]; exact Fin.cons_self_tail g
        · intro x _
          simp
      rw [fib, Finset.card_sdiff, Finset.inter_eq_left.mpr sub, cS, hyp']
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
      refine ⟨fun i => hg.1 i.succ, ?_⟩
      have := hg.2
      rw [← Fin.cons_self_tail g, linearIndependent_finCons] at this
      exact this.1


open Classical in
theorem mainCount {e : ℕ} (h : Fin (e+1) → ZMod 2) (hh : h ≠ 0) (c : ZMod 2) :
    (Finset.univ.filter (fun g : Fin (e+1) → Fin (e+1) → ZMod 2 => Function.Injective g ∧
      (∀ k, g k ⬝ᵥ h = c) ∧ ∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) → z = 0 ∨ z = h)).card =
      2^e * ∏ i ∈ Finset.range e, (2^e - 2^i) := by
  have hyp : 2 * (Finset.univ.filter (fun y => h ⬝ᵥ y = c)).card = 2^(e+1) := half h hh c
  have hc : (Finset.univ.filter (fun y : Fin (e+1) → ZMod 2 => y ⬝ᵥ h = c)).card = 2^e := by
    simp only [dotProduct_comm _ h]; rw [pow_succ] at hyp; omega
  let W := fun g : Fin (e+1) → Fin (e+1) → ZMod 2 => fun k : Fin e => g k.succ + g 0
  have char (g : Fin (e+1) → Fin (e+1) → ZMod 2) :
      (Function.Injective g ∧ (∀ k, g k ⬝ᵥ h = c) ∧
        ∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) → z = 0 ∨ z = h) ↔
      g 0 ⬝ᵥ h = c ∧ ((∀ k, W g k ⬝ᵥ h = 0) ∧ LinearIndependent (ZMod 2) (W g)) := by
    have hzW : ∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) ↔ ∀ k, W g k ⬝ᵥ z = 0 := by
      intro z; constructor
      · intro H k; exact H k.succ 0
      · intro H k l
        have e0 : ∀ k, (g k + g 0) ⬝ᵥ z = 0 := by
          intro k; refine Fin.cases ?_ (fun k => H k) k
          rw [vv, zero_dotProduct]
        have : g k + g l = (g k + g 0) + (g l + g 0) := by
          rw [add_add_add_comm, vv, add_zero]
        rw [this, add_dotProduct, e0, e0, add_zero]
    have hcW : (∀ k, g k ⬝ᵥ h = c) ↔ g 0 ⬝ᵥ h = c ∧ ∀ k, W g k ⬝ᵥ h = 0 := by
      constructor
      · intro H; refine ⟨H 0, fun k => ?_⟩; simp only [W, add_dotProduct, H, z2]
      · rintro ⟨H0, H⟩ k; refine Fin.cases H0 (fun k => ?_) k
        have := H k; simp only [W, add_dotProduct, H0] at this
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ this
    constructor
    · rintro ⟨_, hcc, hW⟩
      obtain ⟨h0, hw⟩ := hcW.mp hcc
      exact ⟨h0, hw, (kerIff h hh (W g) hw).mp (fun z hz => hW z ((hzW z).mpr hz))⟩
    · rintro ⟨h0, hw, hli⟩
      refine ⟨?_, hcW.mpr ⟨h0, hw⟩, fun z hz => (kerIff h hh (W g) hw).mpr hli z ((hzW z).mp hz)⟩
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd (show W g j = 0 by simp only [W, ← hab, vv]) (hli.ne_zero j)
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd (show W g i = 0 by simp only [W, hab, vv]) (hli.ne_zero i)
        | succ j => exact congrArg Fin.succ (hli.injective (show W g i = W g j by simp only [W, hab]))
  rw [Finset.card_eq_sum_card_fiberwise (f := W)
    (t := Finset.univ.filter (fun w : Fin e → Fin (e+1) → ZMod 2 =>
      (∀ i, w i ⬝ᵥ h = 0) ∧ LinearIndependent (ZMod 2) w))]
  · have fibc : ∀ w ∈ Finset.univ.filter (fun w : Fin e → Fin (e+1) → ZMod 2 =>
        (∀ i, w i ⬝ᵥ h = 0) ∧ LinearIndependent (ZMod 2) w),
        ((Finset.univ.filter (fun g : Fin (e+1) → Fin (e+1) → ZMod 2 => Function.Injective g ∧
          (∀ k, g k ⬝ᵥ h = c) ∧ ∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) → z = 0 ∨ z = h)).filter
            (fun g => W g = w)).card = 2^e := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [← hc]
      apply Finset.card_nbij' (fun g => g 0)
        (fun x => (Fin.cons x (fun k => w k + x) : Fin (e+1) → Fin (e+1) → ZMod 2))
      · intro g hg
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hg ⊢
        exact ((char g).mp hg.1).1
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hx ⊢
        have hW : W (Fin.cons x (fun k => w k + x)) = w := by
          funext k; simp only [W, Fin.cons_succ, Fin.cons_zero, add_assoc, vv, add_zero]
        refine ⟨(char _).mpr ⟨by simpa using hx, by rw [hW]; exact hw⟩, hW⟩
      · intro g hg
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hg
        obtain ⟨_, hgw⟩ := hg
        funext k; refine Fin.cases ?_ (fun k => ?_) k
        · simp
        · simp only [Fin.cons_succ, ← hgw, W, add_assoc, vv, add_zero]
      · intro x _; simp
    rw [Finset.sum_congr rfl fibc, Finset.sum_const, smul_eq_mul, liCount h hh e le_rfl, mul_comm]
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
    exact ((char g).mp hg).2

open Classical in
theorem dirCount {e : ℕ} (R : (Fin (e+1) → ZMod 2) → ZMod 2) :
    (Finset.univ.filter (fun g : Fin (e+1) → Fin (e+1) → ZMod 2 => Function.Injective g ∧
      ∃ (h : Fin (e+1) → ZMod 2) (c : ZMod 2), h ≠ 0 ∧ (∀ k, g k ⬝ᵥ h = c) ∧
        (∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) → z = 0 ∨ z = h) ∧ ∀ x, R (x+h) + R x = 1 + c)).card =
    (Finset.univ.filter (fun h : Fin (e+1) → ZMod 2 =>
      h ≠ 0 ∧ ∃ a : ZMod 2, ∀ x, R (x+h) + R x = a)).card *
      (2^e * ∏ i ∈ Finset.range e, (2^e - 2^i)) := by
  let D := Finset.univ.filter (fun h : Fin (e+1) → ZMod 2 =>
      h ≠ 0 ∧ ∃ a : ZMod 2, ∀ x, R (x+h) + R x = a)
  let F := fun h : Fin (e+1) → ZMod 2 => Finset.univ.filter (fun g : Fin (e+1) → Fin (e+1) → ZMod 2 =>
    Function.Injective g ∧ (∀ k, g k ⬝ᵥ h = 1 + (R h + R 0)) ∧
      ∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) → z = 0 ∨ z = h)
  have eq : Finset.univ.filter (fun g : Fin (e+1) → Fin (e+1) → ZMod 2 => Function.Injective g ∧
      ∃ (h : Fin (e+1) → ZMod 2) (c : ZMod 2), h ≠ 0 ∧ (∀ k, g k ⬝ᵥ h = c) ∧
        (∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) → z = 0 ∨ z = h) ∧ ∀ x, R (x+h) + R x = 1 + c) =
      D.biUnion F := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, D, F]
    constructor
    · rintro ⟨inj, h, c, hh, hc, hW, hR⟩
      have cc : c = 1 + (R h + R 0) := by
        have := hR 0; rw [zero_add] at this; rw [this]
        exact (by decide : ∀ t : ZMod 2, t = 1 + (1 + t)) c
      exact ⟨h, ⟨hh, 1 + c, hR⟩, inj, fun k => (hc k).trans cc, hW⟩
    · rintro ⟨h, ⟨hh, a, ha⟩, inj, hc, hW⟩
      refine ⟨inj, h, _, hh, hc, hW, fun x => ?_⟩
      have := ha 0; rw [zero_add] at this
      rw [ha x, this]
      exact (by decide : ∀ t : ZMod 2, t = 1 + (1 + t)) a
  rw [eq, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun h hh => mainCount h (Finset.mem_filter.mp hh).2.1 (1 + (R h + R 0))),
      Finset.sum_const, smul_eq_mul]
  · intro h1 hh1 h2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g g1 g2
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at g1 g2
    have hz : ∀ k l, (g k + g l) ⬝ᵥ h1 = 0 := by
      intro k l; rw [add_dotProduct, g1.2.1 k, g1.2.1 l, z2]
    rcases g2.2.2 h1 hz with h0 | h12
    · exact (Finset.mem_filter.mp hh1).2.1 h0
    · exact hne h12

theorem orderCount {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (P : Finset α → Prop)
    [DecidablePred P] :
    d.factorial * (Finset.univ.filter (fun S : Finset α => S.card = d ∧ P S)).card =
    (Finset.univ.filter (fun f : Fin d → α =>
      Function.Injective f ∧ P (Finset.univ.image f))).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin d → α => Finset.univ.image f)
    (t := Finset.univ.filter (fun S : Finset α => S.card = d ∧ P S))]
  · have fib : ∀ S ∈ Finset.univ.filter (fun S : Finset α => S.card = d ∧ P S),
        ((Finset.univ.filter (fun f : Fin d → α =>
          Function.Injective f ∧ P (Finset.univ.image f))).filter
          (fun f => Finset.univ.image f = S)).card = d.factorial := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have cardS : Fintype.card S = d := by simp [hS.1]
      have e0 : Fin d ≃ S := (Fintype.equivFinOfCardEq cardS).symm
      have huniv : (Finset.univ : Finset (Fin d ≃ S)).card = d.factorial := by
        rw [Finset.card_univ, Fintype.card_equiv e0, Fintype.card_fin]
      rw [← huniv]; symm
      apply Finset.card_bij (fun (e : Fin d ≃ S) _ => fun k => (e k : α))
      · intro e _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have img : Finset.univ.image (fun k => (e k : α)) = S := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩; exact (e k).2
          · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
        refine ⟨⟨fun a b hab => e.injective (Subtype.ext hab), by rw [img]; exact hS.2⟩, img⟩
      · intro e1 _ e2 _ h
        ext k; exact congrFun h k
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        obtain ⟨⟨inj, _⟩, img⟩ := hf
        have mem : ∀ k, f k ∈ S := fun k => img ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)
        refine ⟨Equiv.ofBijective (fun k => (⟨f k, mem k⟩ : S))
          ⟨fun a b hab => inj (congrArg Subtype.val hab), ?_⟩, Finset.mem_univ _, rfl⟩
        rintro ⟨x, hx⟩
        rw [← img] at hx
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
        exact ⟨k, Subtype.ext hk⟩
    rw [Finset.sum_congr rfl fib, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
    exact ⟨by rw [Finset.card_image_of_injective _ hf.1]; simp, hf.2⟩

theorem splitCount {α : Type*} [Fintype α] [DecidableEq α] (q : α → Prop) [DecidablePred q]
    (P : Finset α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun T : Finset α => P (T.filter q))).card =
      ((Finset.univ.filter q).powerset.filter P).card *
        2^(Finset.univ.filter (fun a => ¬ q a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun T : Finset α => T.filter q)
    (t := (Finset.univ.filter q).powerset.filter P)]
  · have fib : ∀ S ∈ (Finset.univ.filter q).powerset.filter P,
        ((Finset.univ.filter (fun T : Finset α => P (T.filter q))).filter
          (fun T => T.filter q = S)).card = 2^(Finset.univ.filter (fun a => ¬ q a)).card := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [← Finset.card_powerset]
      apply Finset.card_nbij' (fun T => T.filter (fun a => ¬ q a)) (fun U => S ∪ U)
      · intro T _
        simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
      · intro U hU
        simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
          Finset.coe_subset] at hU
        have : (S ∪ U).filter q = S := by
          ext a; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨ha | ha, hq⟩
            · exact ha
            · exact absurd hq (by simpa using hU ha)
          · intro ha; exact ⟨Or.inl ha, by simpa using hS.1 ha⟩
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, this]
        exact ⟨hS.2, trivial⟩
      · intro T hT
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq] at hT
        simp only
        rw [← hT.2]
        exact Finset.filter_union_filter_not_eq q T
      · intro U hU
        simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
          Finset.coe_subset] at hU
        ext a; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha | ha, hq⟩
          · exact absurd (by simpa using hS.1 ha) hq
          · exact ha
        · intro ha; exact ⟨Or.inr ha, by simpa using hU ha⟩
    rw [Finset.sum_congr rfl fib, Finset.sum_const, smul_eq_mul]
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.coe_powerset, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    refine ⟨fun a ha => ?_, hT⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2


section Mat
variable {e : ℕ} (v : Fin (2^(e+1)) ≃ (Fin (e+1) → ZMod 2))
  (Q R : (Fin (e+1) → ZMod 2) → ZMod 2) (A : Fin (2^(e+1)) → Fin (2^(e+1)) → Bool)
  (hA : ∀ i j, A i j = true ↔ v i ⬝ᵥ v j + Q (v i) + R (v j) = 1)
include hA

theorem liveIff (i) : (∃ j k, A i j ≠ A i k) ↔ ¬ ∃ s : ZMod 2, ∀ x, R x = v i ⬝ᵥ x + s := by
  constructor
  · rintro ⟨j, k, hjk⟩ ⟨s, hs⟩
    rw [boolNe (hA i j) (hA i k), hs (v j), hs (v k)] at hjk
    exact (by decide : ∀ a b q s : ZMod 2, ¬ (a + q + (a + s) + (b + q + (b + s)) = 1)) _ _ _ _ hjk
  · intro hn
    push_neg at hn
    obtain ⟨y, hy⟩ := hn (R 0)
    refine ⟨v.symm y, v.symm 0, ?_⟩
    rw [boolNe (hA _ _) (hA _ _), Equiv.apply_symm_apply, Equiv.apply_symm_apply, dotProduct_zero]
    exact (by decide : ∀ a q r r0 : ZMod 2, r ≠ a + r0 → a + q + r + (0 + q + r0) = 1) _ _ _ _ hy

theorem distLem (i k) (hik : i ≠ k) :
    2 * (Finset.univ.filter (fun j => A i j ≠ A k j)).card = 2^(e+1) := by
  have hv : v i + v k ≠ 0 := fun h0 => hik (v.injective (eqOfAdd h0))
  have eqc : (Finset.univ.filter (fun j => A i j ≠ A k j)).card =
      (Finset.univ.filter (fun y : Fin (e+1) → ZMod 2 =>
        (v i + v k) ⬝ᵥ y = 1 + Q (v i) + Q (v k))).card := by
    apply Finset.card_nbij' (fun j => v j) (fun y => v.symm y)
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
      rw [boolNe (hA i j) (hA k j)] at hj
      rw [add_dotProduct]
      exact (by decide : ∀ a b qi qk r : ZMod 2,
        a + qi + r + (b + qk + r) = 1 → a + b = 1 + qi + qk) _ _ _ _ _ hj
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      rw [boolNe (hA _ _) (hA _ _), Equiv.apply_symm_apply]
      rw [add_dotProduct] at hy
      exact (by decide : ∀ a b qi qk r : ZMod 2,
        a + b = 1 + qi + qk → a + qi + r + (b + qk + r) = 1) _ _ _ _ _ hy
    · intro j _; simp
    · intro y _; simp
  rw [eqc]
  exact half (v i + v k) hv (1 + Q (v i) + Q (v k))

theorem colIff : (∃ u, ∀ i, A i u = true → ∀ k, A i k = true) ↔
    ∃ u : Fin (e+1) → ZMod 2, ∀ t, (∃ s : ZMod 2, ∀ x, R x = t ⬝ᵥ x + s) ∨
      Q t = t ⬝ᵥ u + R u := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨v u, fun t => ?_⟩
    by_cases ht : ∃ s : ZMod 2, ∀ x, R x = t ⬝ᵥ x + s
    · exact Or.inl ht
    · right
      obtain ⟨j, k, hjk⟩ := (liveIff v Q R A hA (v.symm t)).mpr (by simpa using ht)
      have hf : ¬ A (v.symm t) u = true := by
        intro h1; exact hjk ((hu _ h1 j).trans (hu _ h1 k).symm)
      rw [hA, Equiv.apply_symm_apply] at hf
      exact (by decide : ∀ a q r : ZMod 2, ¬ (a + q + r = 1) → q = a + r) _ _ _ hf
  · rintro ⟨u, hu⟩
    refine ⟨v.symm u, fun i hi k => ?_⟩
    rw [hA, Equiv.apply_symm_apply] at hi
    rw [hA]
    rcases hu (v i) with ⟨s, hs⟩ | hq
    · rw [hs] at hi; rw [hs]
      exact (by decide : ∀ a b q s : ZMod 2, a + q + (a + s) = 1 → b + q + (b + s) = 1) _ _ _ _ hi
    · rw [hq] at hi
      exact absurd hi ((by decide : ∀ a r : ZMod 2, ¬ (a + (a + r) + r = 1)) _ _)

theorem sepLIff (T L : Finset (Fin (2^(e+1))))
    (hL : ∀ i, i ∈ L ↔ i ∈ T ∧ ¬ ∃ s : ZMod 2, ∀ x, R x = v i ⬝ᵥ x + s) :
    (∀ j k, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) ↔
      ∀ y y', y ≠ y' → ∃ i ∈ L, v i ⬝ᵥ (y + y') + R y + R y' = 1 := by
  have key : ∀ i j k, A i j ≠ A i k ↔ v i ⬝ᵥ (v j + v k) + R (v j) + R (v k) = 1 := by
    intro i j k
    rw [boolNe (hA i j) (hA i k), dotProduct_add]
    exact (by decide : ∀ a b q r r' : ZMod 2,
      (a + q + r + (b + q + r') = 1 ↔ a + b + r + r' = 1)) _ _ _ _ _
  have flat0 : ∀ i y y', (∃ s : ZMod 2, ∀ x, R x = v i ⬝ᵥ x + s) →
      v i ⬝ᵥ (y + y') + R y + R y' ≠ 1 := by
    rintro i y y' ⟨s, hs⟩
    rw [hs y, hs y', dotProduct_add]
    exact (by decide : ∀ a b s : ZMod 2, ¬ (a + b + (a + s) + (b + s) = 1)) _ _ _
  constructor
  · intro S y y' hne
    obtain ⟨i, hiT, hne'⟩ := S (v.symm y) (v.symm y') (v.symm.injective.ne hne)
    rw [key, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hne'
    exact ⟨i, (hL i).mpr ⟨hiT, fun hf => flat0 i y y' hf hne'⟩, hne'⟩
  · intro S j k hne
    obtain ⟨i, hi, hv⟩ := S (v j) (v k) (v.injective.ne hne)
    exact ⟨i, ((hL i).mp hi).1, (key i j k).mpr hv⟩

end Mat

theorem zA : ∀ c s : ZMod 2, ¬ (c + s + s = 1 + c) := by decide
theorem zB : ∀ ta ta' s s' : ZMod 2, ta + s = ta' + s' → 0 + s = 0 + s' → ta = ta' := by decide

end PEqualNP.Outside.L_lib_2425B

open PEqualNP.Outside.L_lib_2425 PEqualNP.Outside.L_lib_2425B Matrix

theorem PEqualNP.Outside.L_lib_2425 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : ℕ, 0 < d →
  let n := 2^d
  let m := n
  let V := Fin d → ZMod 2
  let dot := fun x y : V => ∑ a : Fin d, x a * y a
  ∀ (v : Fin n ≃ V) (Q R : V → ZMod 2),
  let A := fun i j : Fin n => decide (dot (v i) (v j) + Q (v i) + R (v j) = 1)
  let flat := fun t : V => ∃ s : ZMod 2, ∀ x, R x = dot t x + s
  let aligned := ∃ u : V, ∀ t : V, flat t ∨ Q t = dot t u + R u
  let directions := Finset.univ.filter (fun h : V =>
    h ≠ 0 ∧ ∃ a : ZMod 2, ∀ x, R (x+h) + R x = a)
  let lit := fun (p : ℕ) (i : Fin p) (S : Finset (Fin p)) =>
    List.ofFn fun j : Fin p => decide (i = j ∧ j ∈ S)
  let good := fun (T : Finset (Fin n)) =>
    (∀ j k : Fin n, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) ∧
    ∃ (H M : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin d → ℕ),
      PEqualNP.MetaComplexity.Monotone2 H ∧ PEqualNP.MetaComplexity.Monotone2 M ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) H ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+d) M ∧
      (∀ h, tap h < n+m+H.size) ∧ M.output < n+d+M.size ∧
      ∀ i j, let w := H.wires (lit n i (Finset.univ \ T) ++ lit m j Finset.univ)
             M.eval (lit n i Finset.univ ++ List.ofFn (fun h =>
               !(w.getD (tap h) false))) = A i j
  (∀ T, let L := T.filter (fun i => ¬ flat (v i))
        good T ↔ aligned ∧ L.card = d ∧
          ∃ (h : V) (c : ZMod 2), h ≠ 0 ∧
            (∀ i ∈ L, dot (v i) h = c) ∧
            (∀ z : V, (∀ i ∈ L, ∀ k ∈ L, dot (v i + v k) z = 0) → z = 0 ∨ z = h) ∧
            ∀ x, R (x+h) + R x = 1+c) ∧
  d.factorial * (Finset.univ.filter good).card =
    (if aligned then (if ∃ t, flat t then 2 else 1) * directions.card *
      2^(d-1) * ∏ i ∈ Finset.range (d-1), (2^(d-1) - 2^i) else 0) := by
  intro d hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n m V dot v Q R A flat aligned directions lit good
  have hA : ∀ i j, A i j = true ↔ v i ⬝ᵥ v j + Q (v i) + R (v j) = 1 := by
    intro i j; simp only [A, decide_eq_true_iff]; exact Iff.rfl
  have hlive := liveIff v Q R A hA
  have hrows : ∀ T, rows A T = T.filter (fun i => ¬ flat (v i)) := by
    intro T; ext i
    rw [rows, Finset.mem_filter, Finset.mem_filter, hlive i]
    exact Iff.rfl
  have hsepB : ∀ T, (∀ j k : Fin n, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) →
      ((∃ B : Fin n → Cube (e+1), Bank A T B) ↔
        (T.filter (fun i => ¬ flat (v i))).card = e+1 ∧ aligned) := by
    intro T sep
    rw [bankIff A T sep (fun i _ k _ hik => distLem v Q R A hA i k hik), hrows T,
      colIff v Q R A hA]
    exact Iff.rfl
  have hlit : ∀ p i S, lit p i S = lamp p i S := by
    intro p i S; simp only [lit, lamp]
  have hgood : ∀ T, good T ↔ (∀ j k : Fin n, j ≠ k → ∃ i ∈ T, A i j ≠ A i k) ∧
      ∃ B : Fin n → Cube (e+1), Bank A T B := by
    intro T
    constructor
    · rintro ⟨s, H, M, tap, a1, a2, a3, a4, a5, a6, a7⟩
      simp only [hlit] at a7
      exact ⟨s, (circIff A T).mp ⟨H, M, tap, a1, a2, a3, a4, a5, a6, by convert a7⟩⟩
    · rintro ⟨s, hB⟩
      obtain ⟨H, M, tap, a1, a2, a3, a4, a5, a6, a7⟩ := (circIff A T).mpr hB
      refine ⟨s, H, M, tap, a1, a2, a3, a4, a5, a6, ?_⟩
      simp only [hlit]
      convert a7
  let Hc : Finset (Fin n) → Prop := fun S => ∃ (h : V) (c : ZMod 2), h ≠ 0 ∧
    (∀ i ∈ S, v i ⬝ᵥ h = c) ∧
    (∀ z : V, (∀ i ∈ S, ∀ k ∈ S, (v i + v k) ⬝ᵥ z = 0) → z = 0 ∨ z = h) ∧
    ∀ x, R (x+h) + R x = 1+c
  have hsepH : ∀ L : Finset (Fin n), L.card = e+1 →
      ((∀ y y' : V, y ≠ y' → ∃ i ∈ L, v i ⬝ᵥ (y + y') + R y + R y' = 1) ↔ Hc L) :=
    fun L hL => sepIff L (fun i => v i) hL R
  have iffPart : ∀ T : Finset (Fin n), good T ↔ aligned ∧
      (T.filter (fun i => ¬ flat (v i))).card = e+1 ∧ Hc (T.filter (fun i => ¬ flat (v i))) := by
    intro T
    have hsL := sepLIff v Q R A hA T (T.filter (fun i => ¬ flat (v i))) (fun i => Finset.mem_filter)
    rw [hgood T]
    constructor
    · rintro ⟨sep, hB⟩
      obtain ⟨hc, hal⟩ := (hsepB T sep).mp hB
      exact ⟨hal, hc, (hsepH _ hc).mp (hsL.mp sep)⟩
    · rintro ⟨hal, hc, H⟩
      have sep := hsL.mpr ((hsepH _ hc).mpr H)
      exact ⟨sep, (hsepB T sep).mpr ⟨hc, hal⟩⟩
  refine ⟨iffPart, ?_⟩
  have nonflat : ∀ S, Hc S → ∀ i ∈ S, ¬ flat (v i) := by
    rintro S ⟨h, c, hh, hc, _, hR⟩ i hi ⟨s, hs⟩
    have hs' : ∀ x, R x = v i ⬝ᵥ x + s := hs
    have h1 := hR 0
    simp only [hs', zero_add, dotProduct_zero] at h1
    have h2 : v i ⬝ᵥ h = c := hc i hi
    rw [h2] at h1
    exact zA _ _ h1
  have flatUnique : ∀ t t', flat t → flat t' → t = t' := by
    rintro t t' ⟨s, hs⟩ ⟨s', hs'⟩
    have hs1 : ∀ x, R x = t ⬝ᵥ x + s := hs
    have hs2 : ∀ x, R x = t' ⬝ᵥ x + s' := hs'
    funext a
    have h1 := hs1 (Pi.single a 1); have h2 := hs2 (Pi.single a 1)
    have h3 := hs1 0; have h4 := hs2 0
    rw [dotProduct_single, mul_one] at h1 h2
    rw [dotProduct_zero] at h3 h4
    rw [h1] at h2; rw [h3] at h4
    exact zB _ _ _ _ h2 h4
  by_cases hal : aligned
  · rw [if_pos hal]
    have c1 : Finset.univ.filter good = Finset.univ.filter (fun T : Finset (Fin n) =>
        (fun S : Finset (Fin n) => S.card = e+1 ∧ Hc S) (T.filter (fun i => ¬ flat (v i)))) := by
      apply Finset.filter_congr; intro T _; rw [iffPart T]; simp only [hal, true_and]
    rw [c1, splitCount (fun i => ¬ flat (v i)) (fun S : Finset (Fin n) => S.card = e+1 ∧ Hc S)]
    have c3 : (Finset.univ.filter (fun i => ¬ flat (v i))).powerset.filter
        (fun S : Finset (Fin n) => S.card = e+1 ∧ Hc S) =
        Finset.univ.filter (fun S : Finset (Fin n) => S.card = e+1 ∧ Hc S) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨fun i hi => ?_, h⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact nonflat S h.2 i hi
    rw [c3]
    have hF : ∀ inst : DecidablePred (fun a => ¬ ¬ flat (v a)),
        2 ^ (@Finset.filter _ (fun a => ¬ ¬ flat (v a)) inst Finset.univ).card =
          if ∃ t, flat t then 2 else 1 := by
      intro inst
      split_ifs with hex
      · obtain ⟨t, ht⟩ := hex
        have : (@Finset.filter _ (fun a => ¬ ¬ flat (v a)) inst Finset.univ) = {v.symm t} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            Finset.mem_singleton]
          constructor
          · intro hi; rw [← flatUnique _ _ hi ht]; simp
          · rintro rfl; simpa using ht
        rw [this, Finset.card_singleton, pow_one]
      · have : (@Finset.filter _ (fun a => ¬ ¬ flat (v a)) inst Finset.univ) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro i _ hi; exact hex ⟨_, not_not.mp hi⟩
        rw [this, Finset.card_empty, pow_zero]
    have o : (e+1).factorial *
        (Finset.univ.filter (fun S : Finset (Fin n) => S.card = e+1 ∧ Hc S)).card =
        (Finset.univ.filter (fun f : Fin (e+1) → Fin n =>
          Function.Injective f ∧ Hc (Finset.univ.image f))).card := by
      convert orderCount (e+1) Hc
    have dc : (Finset.univ.filter (fun g : Fin (e+1) → V => Function.Injective g ∧
        ∃ (h : V) (c : ZMod 2), h ≠ 0 ∧ (∀ k, g k ⬝ᵥ h = c) ∧
        (∀ z, (∀ k l, (g k + g l) ⬝ᵥ z = 0) → z = 0 ∨ z = h) ∧ ∀ x, R (x+h) + R x = 1 + c)).card =
        directions.card * (2^e * ∏ i ∈ Finset.range e, (2^e - 2^i)) := by
      convert dirCount R
    have hX : (e+1).factorial *
        (Finset.univ.filter (fun S : Finset (Fin n) => S.card = e+1 ∧ Hc S)).card =
        directions.card * (2^e * ∏ i ∈ Finset.range e, (2^e - 2^i)) := by
      rw [o, ← dc]
      apply Finset.card_nbij' (fun f k => v (f k)) (fun g k => v.symm (g k))
      · intro f hf
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
        obtain ⟨inj, h, c, hh, hc, hW, hR⟩ := hf
        refine ⟨fun a b hab => inj (v.injective hab), h, c, hh,
          fun k => hc _ (Finset.mem_image_of_mem f (Finset.mem_univ k)), fun z hz => hW z ?_, hR⟩
        intro i hi k hk
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hk
        exact hz a b
      · intro g hg
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
        obtain ⟨inj, h, c, hh, hc, hW, hR⟩ := hg
        refine ⟨fun a b hab => inj (by simpa using congrArg v hab), h, c, hh, ?_,
          fun z hz => hW z (fun k l => ?_), hR⟩
        · intro i hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi; simpa using hc a
        · simpa using hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) _
            (Finset.mem_image_of_mem _ (Finset.mem_univ l))
      · intro f _; funext k; simp
      · intro g _; funext k; simp
    rw [← mul_assoc, hX, hF, Nat.add_sub_cancel]
    ring
  · rw [if_neg hal]
    have : Finset.univ.filter good = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun T _ hg => hal ((iffPart T).mp hg).1)
    rw [this, Finset.card_empty, mul_zero]
