import Mathlib
import PEqualNP.Defs
-- Signature search of merged L_meta_5551 (live-wire extraction and coverage search adapted there from
-- merged L_meta_1007), generalised to the 4 x 6 table: 17 positive and 7 negative cells, 119-bit signatures,
-- with a memo table of excluded live sets (twins_sig generator).
-- Live-wire extraction and coverage search adapted from merged L_meta_1007.
namespace PEqualNP.Outside.L_meta_60473.Lower

abbrev B := BitVec 119
abbrev Sig := B × B
def top : B := BitVec.allOnes 119
def zero : Sig := (0,0)
def one : Sig := (top,top)
def target : Sig := (top,0)
def neg (a : Sig) : Sig := (~~~a.1,~~~a.2)
def bin (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then (a.1 ||| b.1,a.2 ||| b.2) else (a.1 &&& b.1,a.2 &&& b.2)
def sep (d : Bool) (a : Sig) : B :=
  if d then a.1 ^^^ a.2 else a.1 &&& ~~~a.2
def unionSep (d : Bool) : List Sig → B
  | [] => 0
  | a::l => sep d a ||| unionSep d l

def dropped (del v : List Sig) : List Sig := v.filter (fun x => !(del.contains x))

abbrev Cov := B × B × B

def addCov (z : B) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Sig) : Cov :=
  v.foldr (fun a c => addCov (sep d a) c) (0,0,0)

def takeOne (c : Cov) (a : B) : B := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : B) : B :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : B) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : B) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : B) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Sig} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (sep d a)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem cov_union (d : Bool) (v : List Sig) : (coverage d v).1=unionSep d v := by
  induction v with
  | nil => rfl
  | cons a v ih => change sep d a ||| (coverage d v).1 = (sep d a ||| unionSep d v); rw [ih]

private lemma bin_comm (d : Bool) (a b : Sig) : bin d a b = bin d b a := by
  cases d <;> simp [bin,BitVec.and_comm,BitVec.or_comm]



-- Each bit position pairs a positive and a negative input row.
def hx : List Nat → Nat
  | [] => 0
  | w :: l => w + (hx l <<< 64)
def raw0 : Sig := (BitVec.ofNat 119 0x3ffffffffff, BitVec.ofNat 119 0x0)
def raw1 : Sig := (BitVec.ofNat 119 (hx [0xfffffc0000000000, 0x3f]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1]))
def raw2 : Sig := (BitVec.ofNat 119 (hx [0x0, 0x1ffffffffc0]), BitVec.ofNat 119 (hx [0x408102040810204, 0x4081020408102]))
def raw3 : Sig := (BitVec.ofNat 119 (hx [0x0, 0x7ffe0000000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]))
def raw4 : Sig := (BitVec.ofNat 119 (hx [0x7f, 0xfe0000001fc0]), BitVec.ofNat 119 (hx [0x8102040810204081, 0x1020408102040]))
def raw5 : Sig := (BitVec.ofNat 119 (hx [0x3f80, 0x7f0000000fe000]), BitVec.ofNat 119 (hx [0x204081020408102, 0x2040810204081]))
def raw6 : Sig := (BitVec.ofNat 119 (hx [0x1fc00001fc000, 0x7f00000]), BitVec.ofNat 119 (hx [0x810204081020408, 0x8102040810204]))
def raw7 : Sig := (BitVec.ofNat 119 (hx [0xfe00000fe00000, 0x3f8000000]), BitVec.ofNat 119 (hx [0x1020408102040810, 0x10204081020408]))
def raw8 : Sig := (BitVec.ofNat 119 (hx [0x7f000007f0000000, 0x1fc00000000]), BitVec.ofNat 119 (hx [0x2040810204081020, 0x20408102040810]))
def raw9 : Sig := (BitVec.ofNat 119 (hx [0x800003f800000000, 0x3f]), BitVec.ofNat 119 (hx [0x4489122448912244, 0x44891224489122]))
def raw : List Sig := [raw0,raw1,raw2,raw3,raw4,raw5,raw6,raw7,raw8,raw9]

def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one

-- A set records the distinct signals needed by the remaining gates.
-- Read backwards, a gate replaces its output with the operand or operands.
inductive Live : Nat → Nat → Finset Sig → Prop
  | stop : Live 0 0 {target}
  | unary {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)) :
      Live (k+1) (t+1) (insert a U)
  | binary {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)) :
      Live (k+1) t (insert a (insert b U))

private lemma target_proper : proper target := by unfold proper target zero one top; decide
private lemma live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h with
  | stop => simpa using target_proper
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h with
  | stop => simp
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

private lemma sep_unary (t : Nat) (a : Sig) (i : Nat)
    (h : (sep (decide (0<t)) (neg a)).getLsbD i = true) :
    (sep true a).getLsbD i = true := by
  by_cases hi : i < 119
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 119 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 119
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 119 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 119)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 119) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 119 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 119)] <;> simp [hi]
  | unary ha hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    simp only [Finset.mem_insert] at hx
    simp only [Nat.zero_lt_succ,decide_true]
    rcases hx with rfl | hU
    · exact ⟨_,Finset.mem_insert_self _ _,sep_unary _ _ _ h⟩
    · exact ⟨x,Finset.mem_insert_of_mem hU,sep_weaken _ _ _ hi h⟩
  | binary ha hb hab hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hU
    · rcases sep_binary _ _ _ _ _ h with h | h
      · exact ⟨_,Finset.mem_insert_self _ _,h⟩
      · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),h⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),h⟩
private lemma mem_unionSep (d : Bool) (v : List Sig) (i : Nat) :
    (unionSep d v).getLsbD i = true ↔ ∃ a ∈ v, (sep d a).getLsbD i = true := by
  induction v with
  | nil => simp [unionSep]
  | cons a v ih => simp only [unionSep,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp] <;> aesop

private lemma live_cover {k t S} {v : List Sig} (h : Live k t S) (he : v.toFinset=S) :
    unionSep (decide (0<t)) v = top := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨a,hm,ha⟩ := live_sep h i hi
  have hmem : a ∈ v := List.mem_toFinset.mp (he.symm ▸ hm)
  simpa only [top,BitVec.getLsbD_allOnes,hi,decide_true] using (mem_unionSep _ _ _).2 ⟨a,hmem,ha⟩

private lemma union_append (d : Bool) (l r : List Sig) :
    unionSep d (l++r) = unionSep d l ||| unionSep d r := by
  induction l with
  | nil => simp [unionSep]
  | cons a l ih => simp [unionSep,ih,BitVec.or_assoc]

def keepOf (U : Finset Sig) (del : List Sig) : List Sig := del.filter (fun a => decide (a ∈ U))

private lemma edit_list {v del : List Sig} {U : Finset Sig}
    (hv : v.Nodup) (hd : del.Nodup) (he : v.toFinset = del.toFinset ∪ U) :
    (keepOf U del ++ dropped del v).Nodup ∧ (keepOf U del ++ dropped del v).toFinset = U := by
  have memv (x : Sig) : x ∈ v ↔ x ∈ del ∨ x ∈ U := by
    change x ∈ v ↔ _
    rw [← List.mem_toFinset,he]
    simp
  constructor
  · rw [List.nodup_append]
    refine ⟨hd.filter _,hv.filter _,?_⟩
    intro a ha b hb eq
    subst b
    simp [keepOf] at ha
    simp [dropped] at hb
    exact hb.2 ha.1
  · ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,keepOf,dropped,decide_eq_true_eq,
      Bool.not_eq_true',List.contains_eq_mem,memv]
    by_cases h : x ∈ del <;> simp_all

private lemma recover_perm (del v : List Sig) (hv : v.Nodup) (hd : del.Nodup)
    (hs : ∀ x ∈ del, x ∈ v) : v.Perm (del ++ dropped del v) := by
  apply List.perm_of_nodup_nodup_toFinset_eq hv
  · rw [List.nodup_append]
    refine ⟨hd,hv.filter _,?_⟩
    intro a ha b hb e
    subst b
    simp [dropped] at hb
    exact hb.2 ha
  · ext x
    simp only [List.mem_toFinset,List.mem_append,dropped,List.mem_filter,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not]
    by_cases h : x ∈ del <;> simp_all

private lemma one_rest (d : Bool) {v : List Sig} {a : Sig} (hv : v.Nodup) (ha : a ∈ v) :
    v.length-1=(dropped [a] v).length ∧
      takeOne (coverage d v) (sep d a)=unionSep d (dropped [a] v) := by
  have p := recover_perm [a] v hv (by simp) (by simpa using ha)
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_one _ _).trans (cov_union _ _)

private lemma two_rest (d : Bool) {v : List Sig} {a b : Sig} (hv : v.Nodup)
    (ha : a ∈ v) (hb : b ∈ v) (hab : a ≠ b) :
    v.length-2=(dropped [a,b] v).length ∧
      takeTwo (coverage d v) (sep d a) (sep d b)=unionSep d (dropped [a,b] v) := by
  have p := recover_perm [a,b] v hv (by simp [hab]) (by simp [ha,hb])
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_two _ _ _).trans (cov_union _ _)

open PEqualNP.CircuitLowerBounds

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin false) one
  | .or => xs.foldr (bin true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v

private lemma get_rep (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

private lemma bin_laws (a : Sig) :
    bin false a one = a ∧ bin true a zero = a ∧
    bin false a zero = zero ∧ bin true a one = one ∧
    bin false a a = a ∧ bin true a a = a := by
  obtain ⟨p,n⟩ := a
  simp only [bin,one,zero,top,reduceCtorEq,ite_true,ite_false,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.and_zero,BitVec.or_zero,BitVec.and_self,BitVec.or_self,Prod.mk.injEq,and_self] <;> simp

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one,top]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (w : List Sig) (z : Sig) : Prop :=
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)

private lemma bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witness w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a0,az,ao,aa,aa'⟩ := bin_laws a
  obtain ⟨b1,b0,bz,bo,bb,bb'⟩ := bin_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · rw [bin_comm]; cases d <;> simp_all
  · rw [bin_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a=b
  · subst b; cases d <;> simp_all
  exact Or.inr ⟨d,a,b,ham,hbm,hap,hbp,he,rfl⟩

private lemma gate_rep (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2) :
    represented w (gv w g) ∨ witness w (gv w g) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  cases l with
  | nil =>
    rcases ho with rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl
      · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
      · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
    | cons j l =>
      cases l with
      | cons a l => simp at hl
      | nil =>
        rcases ho with rfl | rfl
        · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)

private lemma pull_gate {w : List Sig} {z : Sig} {k t S} (h : Live k t S)
    (hz : represented w z ∨ witness w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+1 ∧ Live k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live k t (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2)
    (hout : target ∈ execute gs w) :
    ∃ k S, k ≤ gs.length ∧ Live k 0 S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    exact ⟨l,T,by simp; omega,hu,hT⟩

def bit (side : Bool) (i : Fin 119) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 119).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
private lemma bit_neg (s i) (a : Sig) : bit s i (neg a) = !(bit s i a) := by
  cases s <;> simp only [bit,neg,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (s i d) (a b : Sig) : bit s i (bin d a b) =
    (if d then bit s i a || bit s i b else bit s i a && bit s i b) := by
  cases s <;> cases d <;> simp only [bit,bin,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]

private lemma b_read (s i) (w : List Sig) (j : Nat) :
    (w.map (bit s i)).getD j false = bit s i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _ _).symm
  | some a => rfl

private lemma run_bit (s i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit s i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit s i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _ _
    | cons a l ih =>
      change bit s i (bin false _ _) = (_ && _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _ _
    | cons a l ih =>
      change bit s i (bin true _ _) = (_ || _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit s i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _ _

private lemma execute_bits (gs : List Gate) (s i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit s i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit s i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit s i g w (hg g (by simp))]


def table (u : Fin 4) (v : Fin 6) := (917311 : Nat).testBit (6*u.val+v.val)
def coords (side : Bool) (i : Fin 119) : Fin 4 × Fin 6 :=
  if side then ([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1)] : List (Fin 4 × Fin 6)).getD (i.val/7) (0,0)
  else ([(1,0),(1,1),(2,5),(3,2),(3,3),(3,4),(3,5)] : List (Fin 4 × Fin 6)).getD (i.val % 7) (0,0)
private theorem sample_ok : ∀ (s : Bool) (i : Fin 119),
   let q := coords s i
   PEqualNP.Represents.oneEach q.1 q.2 = raw.map (bit s i) ∧ table q.1 q.2 = s := by decide +kernel
private lemma circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (he : PEqualNP.Represents.Represents table C) : target ∈ execute C.gates raw := by
  let w := execute C.gates raw
  have project (s i) : bit s i (w.getD C.output zero) = s := by
    rw [←b_read]
    change ((execute C.gates raw).map _).getD C.output false = _
    rw [execute_bits _ _ _ _ (fun g hg => (h g hg).1)]
    have eq := he (coords s i).1 (coords s i).2
    rw [(sample_ok s i).1,(sample_ok s i).2] at eq
    exact eq
  have et : w.getD C.output zero = target := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project true ⟨i,hi⟩
      change (w.getD C.output zero).1.getLsbD i = true at p
      change _ = (BitVec.allOnes _).getLsbD _
      simpa only [BitVec.getLsbD_allOnes,hi,decide_true] using p
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project false ⟨i,hi⟩
      change (w.getD C.output zero).2.getLsbD i = false at p
      have hz : (0 : B).getLsbD i=false := by simp
      exact p.trans hz.symm
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)

private lemma raw_nd : raw.Nodup := by unfold raw; decide +kernel

def special : List Sig := []
inductive Restricted : Nat → Nat → Finset Sig → Prop
  | stop : Restricted 0 0 {target}
  | unary {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hf : neg a ∉ insert a U) (hr : a ∉ special)
      (tail : Restricted k t (insert (neg a) U)) :
      Restricted (k+1) (t+1) (insert a U)
  | binary {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hf : bin d a b ∉ insert a (insert b U))
      (hra : a ∈ special → d = true ∧ a ∉ U)
      (hrb : b ∈ special → d = true ∧ b ∉ U)
      (tail : Restricted k t (insert (bin d a b) U)) :
      Restricted (k+1) t (insert a (insert b U))

lemma Restricted.live {k t S} (h : Restricted k t S) : Live k t S := by
  induction h with
  | stop => exact Live.stop
  | unary ha hf _ _ ih => exact Live.unary ha hf ih
  | binary ha hb hab hf _ _ _ ih => exact Live.binary ha hb hab hf ih


lemma restrict_live {k t S} (h : Live k t S) : Restricted k t S := by
  induction h with
  | stop => exact Restricted.stop
  | unary ha hf tail ih => exact Restricted.unary ha hf (by simp [special]) ih
  | binary ha hb hab hf tail ih => exact Restricted.binary ha hb hab hf (by simp [special]) (by simp [special]) ih
def gateAvailable (v : List Sig) (g : Sig) : Bool :=
  !(v.contains g) && g != zero && g != one

def tryGate (k t : Nat) (r : List Sig → Bool) (v rest : List Sig) (n : Nat) (c : B) (g : Sig)
    (keep : List (List Sig)) : Bool :=
  let d := decide (0<t)
  let base := sep d g ||| c
  if n = k-t then
    base == top && gateAvailable v g && r (g::rest)
  else keep.any (fun h => decide (n+h.length+1 ≤ k-t+1) &&
    (base ||| unionSep d h == top) && gateAvailable v g && r (g::(h++rest)))

def unaryAt (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a : Sig) : Bool :=
  !(special.contains a) &&
    tryGate k t r v (dropped [a] v) (v.length-1) (takeOne c (sep (decide (0<t)) a)) (neg a) [[],[a]]

def unaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let c := coverage (decide (0<t)) v
  v.any (unaryAt k t r v c)

def allowedKeeps (a b : Sig) : List (List Sig) :=
  [[],[a],[b],[a,b]].filter (fun w => w.all fun x => !(special.contains x))

def fastBinary (r : List Sig → Bool) (v : List Sig) (a b : Sig) (ua ub : B) : Bool :=
  let rest := dropped [a,b] v
  let use := fun (g : Sig) => gateAvailable v g && r (g::rest)
  ((ua &&& ~~~b.1) == 0 && (ub &&& ~~~a.1) == 0 &&
    !(special.contains a) && !(special.contains b) && use (bin false a b)) ||
    ((ua &&& b.2) == 0 && (ub &&& a.2) == 0 && use (bin true a b))

def slowBinary (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a b : Sig) : Bool :=
  let rest := dropped [a,b] v
  let mask := takeTwo c (sep (decide (0<t)) a) (sep (decide (0<t)) b)
  ((!(special.contains a) && !(special.contains b)) &&
    tryGate k t r v rest (v.length-2) mask (bin false a b) [[],[a],[b],[a,b]]) ||
    tryGate k t r v rest (v.length-2) mask (bin true a b) (allowedKeeps a b)

def scanPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => false
  | a :: t => t.any (p a) || scanPairs p t

lemma scanPairs_complete {α : Type} (p : α → α → Bool) {a b : α} {v : List α}
    (ha : a ∈ v) (hb : b ∈ v) (hne : a ≠ b)
    (hab : p a b = true) (hba : p b a = true) : scanPairs p v = true := by
  induction v with
  | nil => simp at ha
  | cons h v ih =>
    simp only [scanPairs, Bool.or_eq_true]
    by_cases eqA : a = h
    · subst h
      exact Or.inl (List.any_eq_true.mpr ⟨b, (List.mem_cons.mp hb).resolve_left (Ne.symm hne), hab⟩)
    · have ha' := (List.mem_cons.mp ha).resolve_left eqA
      by_cases eqB : b = h
      · subst h
        exact Or.inl (List.any_eq_true.mpr ⟨a, ha', hba⟩)
      · exact Or.inr (ih ha' ((List.mem_cons.mp hb).resolve_left eqB))

def binaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let d := decide (0<t)
  let c := coverage d v
  if t == 0 && v.length == k+2 then
    let acts := v.map (fun a => (a, c.2.1 &&& sep false a))
    scanPairs (fun a b => fastBinary r v a.1 b.1 a.2 b.2) acts
  else scanPairs (slowBinary k t r v c) v

def stepTest (k t : Nat) (v : List Sig) (u b : List Sig → Bool) : Bool :=
  if t>k+1 ∨ v.length>k+1-t+1 then false else
    v == [target] || (decide (0<t) && unaryMoves k (t-1) u v) || binaryMoves k t b v

def search : Nat → Nat → List Sig → Bool
  | 0, _, v => v == [target]
  | k+1,t,v => stepTest k t v (search k (t-1)) (search k t)

private lemma gate_found {k t m : Nat} {v rest h : List Sig} {g : Sig} {opts : List (List Sig)}
    {S : Finset Sig} {r : List Sig → Bool} (l : Live m t S)
    (hle : m ≤ k) (hp : proper g) (ha : g ∉ v) (hh : h ∈ opts)
    (hn : (g::(h++rest)).Nodup) (he : (g::(h++rest)).toFinset=S)
    (hr : r (g::(h++rest)) = true) : tryGate k t r v rest rest.length (unionSep (decide (0<t)) rest) g opts = true := by
  obtain ⟨ht,hc⟩ := live_size l
  rw [←he,List.toFinset_card_of_nodup hn] at hc
  simp only [List.length_cons,List.length_append] at hc
  have hl : rest.length+h.length+1 ≤ k-t+1 := by omega
  have cv := live_cover l he
  rw [unionSep,union_append] at cv
  have cov : (sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest) ||| unionSep (decide (0<t)) h = top := by
    rw [← cv]; ac_rfl
  by_cases tight : rest.length=k-t
  · have hz : h.length=0 := by omega
    have hem : h=[] := List.length_eq_zero_iff.mp hz
    subst h
    have ok : sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest = top := by
      simpa [unionSep] using cov
    simp [tryGate,tight,ok,gateAvailable,ha,hp.1,hp.2,hr] at *
  · have hav : gateAvailable v g = true := by simp [gateAvailable, ha, hp.1, hp.2]
    simp only [tryGate, ite_eq_right tight, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, hav, and_true]
    exact ⟨h,hh,⟨hl,cov⟩,hr⟩

private lemma unique_needed (c : Cov) (a b : Sig) (op : Bool)
    (h : sep false (bin op a b) ||| takeTwo c (sep false a) (sep false b)=top) :
    ((c.2.1 &&& sep false a) &&& (if op then b.2 else ~~~b.1)) |||
    ((c.2.1 &&& sep false b) &&& (if op then a.2 else ~~~a.1))=0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh := congrArg (fun z : B => z.getLsbD i) h
  clear h
  cases op <;> simp only [sep,bin,ite_false,ite_true,takeTwo,top,BitVec.getLsbD_allOnes,
    BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,BitVec.getLsbD_zero,
    reduceCtorEq,hi,decide_true,Bool.true_and] at hh ⊢ <;>
    cases ax : a.1.getLsbD i <;> cases ay : a.2.getLsbD i <;>
    cases bx : b.1.getLsbD i <;> cases byy : b.2.getLsbD i <;>
    cases um : c.2.1.getLsbD i <;> simp [ax,ay,bx,byy,um] at hh ⊢

private lemma fast_ok {k r v c a b}
    (hlen : v.length-2=k) (h : slowBinary k 0 r v c a b = true) :
    fastBinary r v a b (c.2.1 &&& sep false a) (c.2.1 &&& sep false b) = true := by
  simp only [slowBinary,tryGate,Nat.sub_zero,hlen,ite_true,decide_false,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at h
  simp only [fastBinary, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases h with ⟨⟨ha,hb⟩,⟨hc,hav⟩,hr⟩ | ⟨⟨hc,hav⟩,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b false hc)
    exact Or.inl ⟨⟨⟨⟨h1,h2⟩,ha⟩,hb⟩,hav,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b true hc)
    exact Or.inr ⟨⟨h1,h2⟩,hav,hr⟩

private lemma unary_found {m t k : Nat} {U : Finset Sig} {a : Sig} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a U) (hle : m ≤ k)
    (fresh : neg a ∉ insert a U) (ha : a ∉ special) (l : Restricted m t (insert (neg a) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (neg a) U → r v = true) :
    unaryMoves k t r v = true := by
  let h := keepOf U [a]
  let rest := dropped [a] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨hn,eq⟩ := edit_list (del := [a]) (U := U) hv (by simp) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : neg a ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : neg a ∉ U := fun hm => fresh (Finset.mem_insert_of_mem hm)
  have hnd : (neg a::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (neg a::(h++rest)).toFinset=insert (neg a) U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a]] := by by_cases hm : a ∈ U <;> simp [h,keepOf,hm]
  apply List.any_eq_true.mpr
  refine ⟨a,ah,?_⟩
  unfold unaryAt
  obtain ⟨hlen,hmask⟩ := one_rest (decide (0<t)) hv ah
  rw [hlen,hmask]
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by simp [ha], gate_found l.live hle (live_proper l.live _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩

private lemma slow_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Restricted m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    slowBinary k t r v (coverage (decide (0<t)) v) a b = true := by
  let g := bin d a b
  let h := keepOf U [a,b]
  let rest := dropped [a,b] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨hn,eq⟩ := edit_list (del := [a,b]) (U := U) hv (by simp [hab]) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : g ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : g ∉ U := fun hm => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hnd : (g::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (g::(h++rest)).toFinset=insert g U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a],[b],[a,b]] := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [h,keepOf,ha,hb]
  have allow : h ∈ allowedKeeps a b := by
    apply List.mem_filter.mpr
    refine ⟨opts,List.all_eq_true.mpr (fun x hx => ?_)⟩
    have hm : x ∈ U := (List.mem_filter.mp hx).2 |> of_decide_eq_true
    rcases List.mem_cons.mp (List.mem_filter.mp hx).1 with rfl | hx
    · simpa using fun ha : x ∈ special => (hra ha).2 hm
    · obtain rfl := List.mem_singleton.mp hx
      simpa using fun hb : x ∈ special => (hrb hb).2 hm
  obtain ⟨hlen,hmask⟩ := two_rest (decide (0<t)) hv ah bh hab
  unfold slowBinary
  dsimp only
  rw [hlen,hmask]
  cases d with
  | false =>
    have na : a ∉ special := fun ha => Bool.false_ne_true (hra ha).1
    have nb : b ∉ special := fun hb => Bool.false_ne_true (hrb hb).1
    apply Bool.or_eq_true_iff.mpr
    left
    exact Bool.and_eq_true_iff.mpr ⟨by simp [na,nb],
      gate_found l.live hle (live_proper l.live _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩
  | true =>
    apply Bool.or_eq_true_iff.mpr
    right
    exact gate_found l.live hle (live_proper l.live _ (Finset.mem_insert_self _ _)) nn allow hnd e (ih _ hnd e)

private lemma binary_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Restricted m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    binaryMoves k t r v = true := by
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h1 := slow_found hv he hle hab fresh hra hrb l ih
  have e' : v.toFinset = insert b (insert a U) := by rwa [Finset.insert_comm b a]
  have hf : bin d b a ∉ insert b (insert a U) := by rwa [bin_comm d b a, Finset.insert_comm b a]
  have ht : Restricted m t (insert (bin d b a) U) := by rwa [bin_comm d b a]
  have h2 := slow_found hv e' hle hab.symm hf hrb hra ht (by simpa only [bin_comm d b a] using ih)
  unfold binaryMoves
  split
  · rename_i cut
    simp only [Bool.and_eq_true, beq_iff_eq] at cut
    obtain ⟨rfl,hvlen⟩ := cut
    have hlen : v.length - 2 = k := by omega
    let f := fun x => (x, (coverage false v).2.1 &&& sep false x)
    have na : f a ∈ v.map f := List.mem_map_of_mem ah
    have nb : f b ∈ v.map f := List.mem_map_of_mem bh
    exact scanPairs_complete _ na nb (fun e => hab (congrArg Prod.fst e))
      (fast_ok hlen h1) (fast_ok hlen h2)
  · exact scanPairs_complete _ ah bh hab h1 h2

private lemma reduced_step {m t S : Nat} {s : Finset Sig} {v : List Sig} {u b : List Sig → Bool}
    (h : Restricted m t s) (hb : m ≤ S+1) (hv : v.Nodup) (he : v.toFinset = s)
    (hu : ∀ w, w.Nodup → ∀ l ≤ S, Restricted l (t-1) w.toFinset → u w = true)
    (hb' : ∀ w, w.Nodup → ∀ l ≤ S, Restricted l t w.toFinset → b w = true) :
    stepTest S t v u b = true := by
  have size := live_size h.live
  rw [← he, List.toFinset_card_of_nodup hv] at size
  rw [stepTest, if_neg (by omega)]
  cases h with
  | stop =>
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [he])
    have eq := List.perm_singleton.mp p
    simp [eq]
  | @unary m t U a ha hf hr tail =>
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp, unary_found hv he (by omega) hf hr tail ?_⟩
    intro w hn hs
    exact hu w hn m (by omega) (hs.symm ▸ tail)
  | @binary m t U a b d ha hc hab hf hra hrb tail =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply binary_found hv he (by omega) hab hf hra hrb tail
    intro w hn hs
    exact hb' w hn m (by omega) (hs.symm ▸ tail)

lemma search_complete {m t : Nat} {S : Finset Sig} (h : Restricted m t S) (k : Nat) (hk : m ≤ k)
    (v : List Sig) (hv : v.Nodup) (hs : v.toFinset = S) : search k t v = true := by
  induction k generalizing m t S v with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    cases h
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [hs])
    simp [search, List.perm_singleton.mp p]
  | succ k ih =>
    rw [search]
    apply reduced_step h hk hv hs <;>
      exact fun w hn l hl hh => ih hh hl w hn rfl

def Impossible (k t : Nat) (v : List Sig) : Prop :=
  ∀ m ≤ k, ¬ Restricted m t v.toFinset

lemma exclude_search {k t : Nat} {v : List Sig} (hv : v.Nodup) (hc : search k t v = false) :
    Impossible k t v := by
  intro m hm h
  exact Bool.false_ne_true (hc.symm.trans (search_complete h k hm v hv rfl))



-- Memo table (new in this file).  `ESIG` lists every signature of a stored live set; a stored set is the sorted
-- list of its indices.  `SIT` finds the index of a signature (or BAD); `sit_ok` checks it against `ESIG` once.
def ESIG : List Sig := [(BitVec.ofNat 119 0x3ffffffffff, BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x8000000000000000, 0x3f]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x800003f800000000, 0x3f]), BitVec.ofNat 119 (hx [0x4489122448912244, 0x44891224489122])),
  (BitVec.ofNat 119 (hx [0x800003ffffffffff, 0x3f]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x800003ffffffffff, 0x3f]), BitVec.ofNat 119 (hx [0x4489122448912244, 0x44891224489122])),
  (BitVec.ofNat 119 (hx [0xfffffc0000000000, 0x3f]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0xfffffc0000000000, 0x3f]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0xffffffffffffffff, 0x3f]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0xffffffffffffffff, 0x3f]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0x1fc00001fc000, 0x7f00000]), BitVec.ofNat 119 (hx [0x810204081020408, 0x8102040810204])),
  (BitVec.ofNat 119 (hx [0x1ffffffffffff, 0x7f00000]), BitVec.ofNat 119 (hx [0x810204081020408, 0x8102040810204])),
  (BitVec.ofNat 119 (hx [0x8001fc00001fc000, 0x7f0003f]), BitVec.ofNat 119 (hx [0x810204081020408, 0x8102040810204])),
  (BitVec.ofNat 119 (hx [0x8001fff8001fc000, 0x7f0003f]), BitVec.ofNat 119 (hx [0x4c993264c993264c, 0x4c993264c99326])),
  (BitVec.ofNat 119 (hx [0xfe00000fe00000, 0x3f8000000]), BitVec.ofNat 119 (hx [0x1020408102040810, 0x10204081020408])),
  (BitVec.ofNat 119 (hx [0xfe03ffffffffff, 0x3f8000000]), BitVec.ofNat 119 (hx [0x1020408102040810, 0x10204081020408])),
  (BitVec.ofNat 119 (hx [0x80fe00000fe00000, 0x3f800003f]), BitVec.ofNat 119 (hx [0x1020408102040810, 0x10204081020408])),
  (BitVec.ofNat 119 (hx [0x80fe03f80fe00000, 0x3f800003f]), BitVec.ofNat 119 (hx [0x54a952a54a952a54, 0x54a952a54a952a])),
  (BitVec.ofNat 119 (hx [0xfffc000fffc000, 0x3fff00000]), BitVec.ofNat 119 (hx [0x183060c183060c18, 0x183060c183060c])),
  (BitVec.ofNat 119 (hx [0xffffffffffffff, 0x3fff00000]), BitVec.ofNat 119 (hx [0x183060c183060c18, 0x183060c183060c])),
  (BitVec.ofNat 119 (hx [0x80fffc000fffc000, 0x3fff0003f]), BitVec.ofNat 119 (hx [0x183060c183060c18, 0x183060c183060c])),
  (BitVec.ofNat 119 (hx [0x80fffff80fffc000, 0x3fff0003f]), BitVec.ofNat 119 (hx [0x5cb972e5cb972e5c, 0x5cb972e5cb972e])),
  (BitVec.ofNat 119 (hx [0x7f000007f0000000, 0x1fc00000000]), BitVec.ofNat 119 (hx [0x2040810204081020, 0x20408102040810])),
  (BitVec.ofNat 119 (hx [0x7f0003ffffffffff, 0x1fc00000000]), BitVec.ofNat 119 (hx [0x2040810204081020, 0x20408102040810])),
  (BitVec.ofNat 119 (hx [0xff000007f0000000, 0x1fc0000003f]), BitVec.ofNat 119 (hx [0x2040810204081020, 0x20408102040810])),
  (BitVec.ofNat 119 (hx [0xff0003fff0000000, 0x1fc0000003f]), BitVec.ofNat 119 (hx [0x64c993264c993264, 0x64c993264c9932])),
  (BitVec.ofNat 119 (hx [0x7f01fc07f01fc000, 0x1fc07f00000]), BitVec.ofNat 119 (hx [0x2850a142850a1428, 0x2850a142850a14])),
  (BitVec.ofNat 119 (hx [0x7f01ffffffffffff, 0x1fc07f00000]), BitVec.ofNat 119 (hx [0x2850a142850a1428, 0x2850a142850a14])),
  (BitVec.ofNat 119 (hx [0xff01fc07f01fc000, 0x1fc07f0003f]), BitVec.ofNat 119 (hx [0x2850a142850a1428, 0x2850a142850a14])),
  (BitVec.ofNat 119 (hx [0xff01fffff01fc000, 0x1fc07f0003f]), BitVec.ofNat 119 (hx [0x6cd9b366cd9b366c, 0x6cd9b366cd9b36])),
  (BitVec.ofNat 119 (hx [0x7ffe0007ffe00000, 0x1fff8000000]), BitVec.ofNat 119 (hx [0x3060c183060c1830, 0x3060c183060c18])),
  (BitVec.ofNat 119 (hx [0x7ffe03ffffffffff, 0x1fff8000000]), BitVec.ofNat 119 (hx [0x3060c183060c1830, 0x3060c183060c18])),
  (BitVec.ofNat 119 (hx [0xfffe0007ffe00000, 0x1fff800003f]), BitVec.ofNat 119 (hx [0x3060c183060c1830, 0x3060c183060c18])),
  (BitVec.ofNat 119 (hx [0xfffe03ffffe00000, 0x1fff800003f]), BitVec.ofNat 119 (hx [0x74e9d3a74e9d3a74, 0x74e9d3a74e9d3a])),
  (BitVec.ofNat 119 (hx [0x7ffffc07ffffc000, 0x1fffff00000]), BitVec.ofNat 119 (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c])),
  (BitVec.ofNat 119 (hx [0x7fffffffffffffff, 0x1fffff00000]), BitVec.ofNat 119 (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c])),
  (BitVec.ofNat 119 (hx [0xfffffc07ffffc000, 0x1fffff0003f]), BitVec.ofNat 119 (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c])),
  (BitVec.ofNat 119 (hx [0xffffffffffffc000, 0x1fffff0003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x0, 0x1ffffffffc0]), BitVec.ofNat 119 (hx [0x408102040810204, 0x4081020408102])),
  (BitVec.ofNat 119 (hx [0x3ffffffffff, 0x1ffffffffc0]), BitVec.ofNat 119 (hx [0x408102040810204, 0x4081020408102])),
  (BitVec.ofNat 119 (hx [0x8000000000000000, 0x1ffffffffff]), BitVec.ofNat 119 (hx [0x408102040810204, 0x4081020408102])),
  (BitVec.ofNat 119 (hx [0x800003f800000000, 0x1ffffffffff]), BitVec.ofNat 119 (hx [0x4489122448912244, 0x44891224489122])),
  (BitVec.ofNat 119 (hx [0x800003ffffffffff, 0x1ffffffffff]), BitVec.ofNat 119 (hx [0x4489122448912244, 0x44891224489122])),
  (BitVec.ofNat 119 (hx [0x7f, 0xfe0000001fc0]), BitVec.ofNat 119 (hx [0x8102040810204081, 0x1020408102040])),
  (BitVec.ofNat 119 (hx [0x3ffffffffff, 0xfe0000001fc0]), BitVec.ofNat 119 (hx [0x8102040810204081, 0x1020408102040])),
  (BitVec.ofNat 119 (hx [0xfffffc000000007f, 0xfe0000001fff]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0xffffffffffffffff, 0xfe0000001fff]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0x3f80, 0x7f0000000fe000]), BitVec.ofNat 119 (hx [0x204081020408102, 0x2040810204081])),
  (BitVec.ofNat 119 (hx [0x3ffffffffff, 0x7f0000000fe000]), BitVec.ofNat 119 (hx [0x204081020408102, 0x2040810204081])),
  (BitVec.ofNat 119 (hx [0xfffffc0000003f80, 0x7f0000000fe03f]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0xffffffffffffffff, 0x7f0000000fe03f]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0x0, 0x7ffe0000000000]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x0, 0x7ffe0000000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x3ffffffffff, 0x7ffe0000000000]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x3ffffffffff, 0x7ffe0000000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x8000000000000000, 0x7ffe000000003f]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x8000000000000000, 0x7ffe000000003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x800003f800000000, 0x7ffe000000003f]), BitVec.ofNat 119 (hx [0x4489122448912244, 0x44891224489122])),
  (BitVec.ofNat 119 (hx [0x800003f800000000, 0x7ffe000000003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x800003ffffffffff, 0x7ffe000000003f]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x800003ffffffffff, 0x7ffe000000003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x0, 0x7ffe00000fffc0]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x3fff, 0x7ffe00000fffc0]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0x3ffffffffff, 0x7ffe00000fffc0]), BitVec.ofNat 119 0x0),
  (BitVec.ofNat 119 (hx [0x3ffffffffff, 0x7ffe00000fffc0]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0xfffffc0000003fff, 0x7ffe00000fffff]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0xffffffffffffffff, 0x7ffe00000fffff]), BitVec.ofNat 119 (hx [0x83060c183060c183, 0x3060c183060c1])),
  (BitVec.ofNat 119 (hx [0x1fc00001fc000, 0x7ffe0007f00000]), BitVec.ofNat 119 (hx [0x810204081020408, 0x8102040810204])),
  (BitVec.ofNat 119 (hx [0x1fc00001fc000, 0x7ffe0007f00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x1ffffffffffff, 0x7ffe0007f00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x8001fc00001fc000, 0x7ffe0007f0003f]), BitVec.ofNat 119 (hx [0x810204081020408, 0x8102040810204])),
  (BitVec.ofNat 119 (hx [0x8001fc00001fc000, 0x7ffe0007f0003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x8001fff8001fc000, 0x7ffe0007f0003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0xfe00000fe00000, 0x7ffe03f8000000]), BitVec.ofNat 119 (hx [0x1020408102040810, 0x10204081020408])),
  (BitVec.ofNat 119 (hx [0xfe00000fe00000, 0x7ffe03f8000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xfe03ffffffffff, 0x7ffe03f8000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x80fe00000fe00000, 0x7ffe03f800003f]), BitVec.ofNat 119 (hx [0x1020408102040810, 0x10204081020408])),
  (BitVec.ofNat 119 (hx [0x80fe00000fe00000, 0x7ffe03f800003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x80fe03f80fe00000, 0x7ffe03f800003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0xfffc000fffc000, 0x7ffe03fff00000]), BitVec.ofNat 119 (hx [0x183060c183060c18, 0x183060c183060c])),
  (BitVec.ofNat 119 (hx [0xfffc000fffc000, 0x7ffe03fff00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xffffffffffffff, 0x7ffe03fff00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x80fffc000fffc000, 0x7ffe03fff0003f]), BitVec.ofNat 119 (hx [0x183060c183060c18, 0x183060c183060c])),
  (BitVec.ofNat 119 (hx [0x80fffc000fffc000, 0x7ffe03fff0003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x80fffff80fffc000, 0x7ffe03fff0003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x7f000007f0000000, 0x7ffffc00000000]), BitVec.ofNat 119 (hx [0x2040810204081020, 0x20408102040810])),
  (BitVec.ofNat 119 (hx [0x7f000007f0000000, 0x7ffffc00000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x7f0003ffffffffff, 0x7ffffc00000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xff000007f0000000, 0x7ffffc0000003f]), BitVec.ofNat 119 (hx [0x2040810204081020, 0x20408102040810])),
  (BitVec.ofNat 119 (hx [0xff000007f0000000, 0x7ffffc0000003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xff0003fff0000000, 0x7ffffc0000003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x7f01fc07f01fc000, 0x7ffffc07f00000]), BitVec.ofNat 119 (hx [0x2850a142850a1428, 0x2850a142850a14])),
  (BitVec.ofNat 119 (hx [0x7f01fc07f01fc000, 0x7ffffc07f00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x7f01ffffffffffff, 0x7ffffc07f00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xff01fc07f01fc000, 0x7ffffc07f0003f]), BitVec.ofNat 119 (hx [0x2850a142850a1428, 0x2850a142850a14])),
  (BitVec.ofNat 119 (hx [0xff01fc07f01fc000, 0x7ffffc07f0003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xff01fffff01fc000, 0x7ffffc07f0003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x7ffe0007ffe00000, 0x7ffffff8000000]), BitVec.ofNat 119 (hx [0x3060c183060c1830, 0x3060c183060c18])),
  (BitVec.ofNat 119 (hx [0x7ffe0007ffe00000, 0x7ffffff8000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x7ffe03ffffffffff, 0x7ffffff8000000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xfffe0007ffe00000, 0x7ffffff800003f]), BitVec.ofNat 119 (hx [0x3060c183060c1830, 0x3060c183060c18])),
  (BitVec.ofNat 119 (hx [0xfffe0007ffe00000, 0x7ffffff800003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xfffe03ffffe00000, 0x7ffffff800003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x7ffffc07ffffc000, 0x7ffffffff00000]), BitVec.ofNat 119 (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c])),
  (BitVec.ofNat 119 (hx [0x7ffffc07ffffc000, 0x7ffffffff00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0x7fffffffffffffff, 0x7ffffffff00000]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xfffffc07ffffc000, 0x7ffffffff0003f]), BitVec.ofNat 119 (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c])),
  (BitVec.ofNat 119 (hx [0xfffffc07ffffc000, 0x7ffffffff0003f]), BitVec.ofNat 119 (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c])),
  (BitVec.ofNat 119 (hx [0xffffffffffffc000, 0x7ffffffff0003f]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x0, 0x7fffffffffffc0]), BitVec.ofNat 119 (hx [0x408102040810204, 0x4081020408102])),
  (BitVec.ofNat 119 (hx [0x0, 0x7fffffffffffc0]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e])),
  (BitVec.ofNat 119 (hx [0x8000000000000000, 0x7fffffffffffff]), BitVec.ofNat 119 (hx [0x408102040810204, 0x4081020408102])),
  (BitVec.ofNat 119 (hx [0x800003f800000000, 0x7fffffffffffff]), BitVec.ofNat 119 (hx [0x4489122448912244, 0x44891224489122])),
  (BitVec.ofNat 119 (hx [0x800003f800000000, 0x7fffffffffffff]), BitVec.ofNat 119 (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]))]
def dec (i : Nat) : Sig := ESIG.getD i zero
def BAD : Nat := 113
inductive IT
  | e
  | n (l : IT) (k1 k2 i : Nat) (r : IT)
def IT.find (a : Sig) : IT → Nat
  | .e => BAD
  | .n l k1 k2 i r =>
    if a.1.toNat < k1 then l.find a else if k1 < a.1.toNat then r.find a
    else if a.2.toNat < k2 then l.find a else if k2 < a.2.toNat then r.find a else i
def IT.ok : IT → Bool
  | .e => true
  | .n l k1 k2 i r => (dec i).1.toNat == k1 && (dec i).2.toNat == k2 && l.ok && r.ok
def SIT : IT := (.n (.n (.n (.n (.n (.n (.n .e 0x3ffffffffff 0x0 0 .e) (hx [0x8000000000000000, 0x3f]) 0x0 1 (.n .e (hx [0x800003f800000000, 0x3f]) (hx [0x4489122448912244, 0x44891224489122]) 2 .e)) (hx [0x800003ffffffffff, 0x3f]) 0x0 3 (.n (.n .e (hx [0x800003ffffffffff, 0x3f]) (hx [0x4489122448912244, 0x44891224489122]) 4 .e) (hx [0xfffffc0000000000, 0x3f]) 0x0 5 (.n .e (hx [0xfffffc0000000000, 0x3f]) (hx [0x83060c183060c183, 0x3060c183060c1]) 6 .e))) (hx [0xffffffffffffffff, 0x3f]) 0x0 7 (.n (.n (.n .e (hx [0xffffffffffffffff, 0x3f]) (hx [0x83060c183060c183, 0x3060c183060c1]) 8 .e) (hx [0x1fc00001fc000, 0x7f00000]) (hx [0x810204081020408, 0x8102040810204]) 9 (.n .e (hx [0x1ffffffffffff, 0x7f00000]) (hx [0x810204081020408, 0x8102040810204]) 10 .e)) (hx [0x8001fc00001fc000, 0x7f0003f]) (hx [0x810204081020408, 0x8102040810204]) 11 (.n (.n .e (hx [0x8001fff8001fc000, 0x7f0003f]) (hx [0x4c993264c993264c, 0x4c993264c99326]) 12 .e) (hx [0xfe00000fe00000, 0x3f8000000]) (hx [0x1020408102040810, 0x10204081020408]) 13 .e))) (hx [0xfe03ffffffffff, 0x3f8000000]) (hx [0x1020408102040810, 0x10204081020408]) 14 (.n (.n (.n (.n .e (hx [0x80fe00000fe00000, 0x3f800003f]) (hx [0x1020408102040810, 0x10204081020408]) 15 .e) (hx [0x80fe03f80fe00000, 0x3f800003f]) (hx [0x54a952a54a952a54, 0x54a952a54a952a]) 16 (.n .e (hx [0xfffc000fffc000, 0x3fff00000]) (hx [0x183060c183060c18, 0x183060c183060c]) 17 .e)) (hx [0xffffffffffffff, 0x3fff00000]) (hx [0x183060c183060c18, 0x183060c183060c]) 18 (.n (.n .e (hx [0x80fffc000fffc000, 0x3fff0003f]) (hx [0x183060c183060c18, 0x183060c183060c]) 19 .e) (hx [0x80fffff80fffc000, 0x3fff0003f]) (hx [0x5cb972e5cb972e5c, 0x5cb972e5cb972e]) 20 .e)) (hx [0x7f000007f0000000, 0x1fc00000000]) (hx [0x2040810204081020, 0x20408102040810]) 21 (.n (.n (.n .e (hx [0x7f0003ffffffffff, 0x1fc00000000]) (hx [0x2040810204081020, 0x20408102040810]) 22 .e) (hx [0xff000007f0000000, 0x1fc0000003f]) (hx [0x2040810204081020, 0x20408102040810]) 23 (.n .e (hx [0xff0003fff0000000, 0x1fc0000003f]) (hx [0x64c993264c993264, 0x64c993264c9932]) 24 .e)) (hx [0x7f01fc07f01fc000, 0x1fc07f00000]) (hx [0x2850a142850a1428, 0x2850a142850a14]) 25 (.n (.n .e (hx [0x7f01ffffffffffff, 0x1fc07f00000]) (hx [0x2850a142850a1428, 0x2850a142850a14]) 26 .e) (hx [0xff01fc07f01fc000, 0x1fc07f0003f]) (hx [0x2850a142850a1428, 0x2850a142850a14]) 27 .e)))) (hx [0xff01fffff01fc000, 0x1fc07f0003f]) (hx [0x6cd9b366cd9b366c, 0x6cd9b366cd9b36]) 28 (.n (.n (.n (.n (.n .e (hx [0x7ffe0007ffe00000, 0x1fff8000000]) (hx [0x3060c183060c1830, 0x3060c183060c18]) 29 .e) (hx [0x7ffe03ffffffffff, 0x1fff8000000]) (hx [0x3060c183060c1830, 0x3060c183060c18]) 30 (.n .e (hx [0xfffe0007ffe00000, 0x1fff800003f]) (hx [0x3060c183060c1830, 0x3060c183060c18]) 31 .e)) (hx [0xfffe03ffffe00000, 0x1fff800003f]) (hx [0x74e9d3a74e9d3a74, 0x74e9d3a74e9d3a]) 32 (.n (.n .e (hx [0x7ffffc07ffffc000, 0x1fffff00000]) (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c]) 33 .e) (hx [0x7fffffffffffffff, 0x1fffff00000]) (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c]) 34 .e)) (hx [0xfffffc07ffffc000, 0x1fffff0003f]) (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c]) 35 (.n (.n (.n .e (hx [0xffffffffffffc000, 0x1fffff0003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 36 .e) (hx [0x0, 0x1ffffffffc0]) (hx [0x408102040810204, 0x4081020408102]) 37 (.n .e (hx [0x3ffffffffff, 0x1ffffffffc0]) (hx [0x408102040810204, 0x4081020408102]) 38 .e)) (hx [0x8000000000000000, 0x1ffffffffff]) (hx [0x408102040810204, 0x4081020408102]) 39 (.n (.n .e (hx [0x800003f800000000, 0x1ffffffffff]) (hx [0x4489122448912244, 0x44891224489122]) 40 .e) (hx [0x800003ffffffffff, 0x1ffffffffff]) (hx [0x4489122448912244, 0x44891224489122]) 41 .e))) (hx [0x7f, 0xfe0000001fc0]) (hx [0x8102040810204081, 0x1020408102040]) 42 (.n (.n (.n (.n .e (hx [0x3ffffffffff, 0xfe0000001fc0]) (hx [0x8102040810204081, 0x1020408102040]) 43 .e) (hx [0xfffffc000000007f, 0xfe0000001fff]) (hx [0x83060c183060c183, 0x3060c183060c1]) 44 (.n .e (hx [0xffffffffffffffff, 0xfe0000001fff]) (hx [0x83060c183060c183, 0x3060c183060c1]) 45 .e)) (hx [0x3f80, 0x7f0000000fe000]) (hx [0x204081020408102, 0x2040810204081]) 46 (.n (.n .e (hx [0x3ffffffffff, 0x7f0000000fe000]) (hx [0x204081020408102, 0x2040810204081]) 47 .e) (hx [0xfffffc0000003f80, 0x7f0000000fe03f]) (hx [0x83060c183060c183, 0x3060c183060c1]) 48 .e)) (hx [0xffffffffffffffff, 0x7f0000000fe03f]) (hx [0x83060c183060c183, 0x3060c183060c1]) 49 (.n (.n (.n .e (hx [0x0, 0x7ffe0000000000]) 0x0 50 .e) (hx [0x0, 0x7ffe0000000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 51 (.n .e (hx [0x3ffffffffff, 0x7ffe0000000000]) 0x0 52 .e)) (hx [0x3ffffffffff, 0x7ffe0000000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 53 (.n (.n .e (hx [0x8000000000000000, 0x7ffe000000003f]) 0x0 54 .e) (hx [0x8000000000000000, 0x7ffe000000003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 55 .e))))) (hx [0x800003f800000000, 0x7ffe000000003f]) (hx [0x4489122448912244, 0x44891224489122]) 56 (.n (.n (.n (.n (.n (.n .e (hx [0x800003f800000000, 0x7ffe000000003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 57 .e) (hx [0x800003ffffffffff, 0x7ffe000000003f]) 0x0 58 (.n .e (hx [0x800003ffffffffff, 0x7ffe000000003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 59 .e)) (hx [0x0, 0x7ffe00000fffc0]) 0x0 60 (.n (.n .e (hx [0x3fff, 0x7ffe00000fffc0]) (hx [0x83060c183060c183, 0x3060c183060c1]) 61 .e) (hx [0x3ffffffffff, 0x7ffe00000fffc0]) 0x0 62 (.n .e (hx [0x3ffffffffff, 0x7ffe00000fffc0]) (hx [0x83060c183060c183, 0x3060c183060c1]) 63 .e))) (hx [0xfffffc0000003fff, 0x7ffe00000fffff]) (hx [0x83060c183060c183, 0x3060c183060c1]) 64 (.n (.n (.n .e (hx [0xffffffffffffffff, 0x7ffe00000fffff]) (hx [0x83060c183060c183, 0x3060c183060c1]) 65 .e) (hx [0x1fc00001fc000, 0x7ffe0007f00000]) (hx [0x810204081020408, 0x8102040810204]) 66 (.n .e (hx [0x1fc00001fc000, 0x7ffe0007f00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 67 .e)) (hx [0x1ffffffffffff, 0x7ffe0007f00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 68 (.n (.n .e (hx [0x8001fc00001fc000, 0x7ffe0007f0003f]) (hx [0x810204081020408, 0x8102040810204]) 69 .e) (hx [0x8001fc00001fc000, 0x7ffe0007f0003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 70 .e))) (hx [0x8001fff8001fc000, 0x7ffe0007f0003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 71 (.n (.n (.n (.n .e (hx [0xfe00000fe00000, 0x7ffe03f8000000]) (hx [0x1020408102040810, 0x10204081020408]) 72 .e) (hx [0xfe00000fe00000, 0x7ffe03f8000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 73 (.n .e (hx [0xfe03ffffffffff, 0x7ffe03f8000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 74 .e)) (hx [0x80fe00000fe00000, 0x7ffe03f800003f]) (hx [0x1020408102040810, 0x10204081020408]) 75 (.n (.n .e (hx [0x80fe00000fe00000, 0x7ffe03f800003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 76 .e) (hx [0x80fe03f80fe00000, 0x7ffe03f800003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 77 .e)) (hx [0xfffc000fffc000, 0x7ffe03fff00000]) (hx [0x183060c183060c18, 0x183060c183060c]) 78 (.n (.n (.n .e (hx [0xfffc000fffc000, 0x7ffe03fff00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 79 .e) (hx [0xffffffffffffff, 0x7ffe03fff00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 80 (.n .e (hx [0x80fffc000fffc000, 0x7ffe03fff0003f]) (hx [0x183060c183060c18, 0x183060c183060c]) 81 .e)) (hx [0x80fffc000fffc000, 0x7ffe03fff0003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 82 (.n (.n .e (hx [0x80fffff80fffc000, 0x7ffe03fff0003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 83 .e) (hx [0x7f000007f0000000, 0x7ffffc00000000]) (hx [0x2040810204081020, 0x20408102040810]) 84 .e)))) (hx [0x7f000007f0000000, 0x7ffffc00000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 85 (.n (.n (.n (.n (.n .e (hx [0x7f0003ffffffffff, 0x7ffffc00000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 86 .e) (hx [0xff000007f0000000, 0x7ffffc0000003f]) (hx [0x2040810204081020, 0x20408102040810]) 87 (.n .e (hx [0xff000007f0000000, 0x7ffffc0000003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 88 .e)) (hx [0xff0003fff0000000, 0x7ffffc0000003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 89 (.n (.n .e (hx [0x7f01fc07f01fc000, 0x7ffffc07f00000]) (hx [0x2850a142850a1428, 0x2850a142850a14]) 90 .e) (hx [0x7f01fc07f01fc000, 0x7ffffc07f00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 91 .e)) (hx [0x7f01ffffffffffff, 0x7ffffc07f00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 92 (.n (.n (.n .e (hx [0xff01fc07f01fc000, 0x7ffffc07f0003f]) (hx [0x2850a142850a1428, 0x2850a142850a14]) 93 .e) (hx [0xff01fc07f01fc000, 0x7ffffc07f0003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 94 (.n .e (hx [0xff01fffff01fc000, 0x7ffffc07f0003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 95 .e)) (hx [0x7ffe0007ffe00000, 0x7ffffff8000000]) (hx [0x3060c183060c1830, 0x3060c183060c18]) 96 (.n (.n .e (hx [0x7ffe0007ffe00000, 0x7ffffff8000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 97 .e) (hx [0x7ffe03ffffffffff, 0x7ffffff8000000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 98 .e))) (hx [0xfffe0007ffe00000, 0x7ffffff800003f]) (hx [0x3060c183060c1830, 0x3060c183060c18]) 99 (.n (.n (.n (.n .e (hx [0xfffe0007ffe00000, 0x7ffffff800003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 100 .e) (hx [0xfffe03ffffe00000, 0x7ffffff800003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 101 (.n .e (hx [0x7ffffc07ffffc000, 0x7ffffffff00000]) (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c]) 102 .e)) (hx [0x7ffffc07ffffc000, 0x7ffffffff00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 103 (.n (.n .e (hx [0x7fffffffffffffff, 0x7ffffffff00000]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 104 .e) (hx [0xfffffc07ffffc000, 0x7ffffffff0003f]) (hx [0x3870e1c3870e1c38, 0x3870e1c3870e1c]) 105 .e)) (hx [0xfffffc07ffffc000, 0x7ffffffff0003f]) (hx [0x78f1e3c78f1e3c78, 0x78f1e3c78f1e3c]) 106 (.n (.n (.n .e (hx [0xffffffffffffc000, 0x7ffffffff0003f]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 107 .e) (hx [0x0, 0x7fffffffffffc0]) (hx [0x408102040810204, 0x4081020408102]) 108 (.n .e (hx [0x0, 0x7fffffffffffc0]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 109 .e)) (hx [0x8000000000000000, 0x7fffffffffffff]) (hx [0x408102040810204, 0x4081020408102]) 110 (.n (.n .e (hx [0x800003f800000000, 0x7fffffffffffff]) (hx [0x4489122448912244, 0x44891224489122]) 111 .e) (hx [0x800003f800000000, 0x7fffffffffffff]) (hx [0x7cf9f3e7cf9f3e7c, 0x7cf9f3e7cf9f3e]) 112 .e))))))
private lemma sit_ok : SIT.ok = true := by decide +kernel
def key (a : Sig) : Nat := SIT.find a

private lemma it_spec (a : Sig) : ∀ t : IT, t.ok = true → t.find a ≠ BAD → dec (t.find a) = a
  | .e, _, h => (h rfl).elim
  | .n l k1 k2 i r, hok, h => by
    simp only [IT.ok, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨h1, h2⟩, hl⟩, hr⟩ := hok
    simp only [IT.find] at h ⊢
    split_ifs at h ⊢ with e1 e2 e3 e4
    · exact it_spec a l hl h
    · exact it_spec a r hr h
    · exact it_spec a l hl h
    · exact it_spec a r hr h
    · exact Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l
def srt : List Nat → List Nat
  | [] => []
  | a :: l => ins a (srt l)
def cmpL : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: x, b :: y => if a < b then .lt else if a = b then cmpL x y else .gt
inductive ST
  | e
  | n (l : ST) (c : List Nat) (r : ST)
def ST.states : ST → List (List Nat)
  | .e => []
  | .n l c r => l.states ++ c :: r.states
def ST.find (q : List Nat) : ST → Option (List Nat)
  | .e => none
  | .n l c r =>
    match cmpL q c with
    | .eq => some c
    | .lt => l.find q
    | .gt => r.find q
def known (t : ST) (w : List Sig) : Bool :=
  match t.find (srt (w.map key)) with
  | some c => !(c.contains BAD)
  | none => false

private lemma ins_perm (a : Nat) : ∀ l : List Nat, (ins a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((ins_perm a l).cons b).trans (List.Perm.swap a b l)

private lemma srt_perm : ∀ l : List Nat, (srt l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (ins_perm a (srt l)).trans ((srt_perm l).cons a)

private lemma cmpL_eq : ∀ {x y : List Nat}, cmpL x y = .eq → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpL] at h
  | _ :: _, [], h => by simp [cmpL] at h
  | a :: x, b :: y, h => by
    simp only [cmpL] at h
    split_ifs at h with h1 h2
    all_goals first
      | exact absurd h (by decide)
      | (subst h2; rw [cmpL_eq h])

private lemma find_mem {q : List Nat} : ∀ {t : ST} {c : List Nat}, t.find q = some c → c ∈ t.states ∧ c = q
  | .e, _, h => by simp [ST.find] at h
  | .n l d r, c, h => by
    simp only [ST.find] at h
    split at h
    · rename_i he
      cases h
      exact ⟨by simp [ST.states], (cmpL_eq he).symm⟩
    · obtain ⟨hm, he⟩ := find_mem h
      exact ⟨by simp [ST.states, hm], he⟩
    · obtain ⟨hm, he⟩ := find_mem h
      exact ⟨by simp [ST.states, hm], he⟩

private lemma known_sound {t : ST} {w : List Sig} (h : known t w = true) :
    ∃ c ∈ t.states, (c.map dec).toFinset = w.toFinset := by
  unfold known at h
  split at h
  · rename_i c hc
    obtain ⟨hm, he⟩ := find_mem hc
    refine ⟨c, hm, ?_⟩
    have hp := (srt_perm (w.map key)).map dec
    rw [List.map_map, ← he] at hp
    have hw : w.map (dec ∘ key) = w := by
      conv_rhs => rw [← List.map_id w]
      refine List.map_congr_left (fun a ha => ?_)
      have hb : key a ≠ BAD := fun hk => by
        have hmem : key a ∈ c := by
          rw [he]; exact (srt_perm _).mem_iff.mpr (List.mem_map_of_mem ha)
        rw [hk] at hmem
        simp [List.contains_eq_mem, hmem] at h
      show dec (key a) = a
      exact it_spec a SIT sit_ok hb
    rw [hw] at hp
    exact List.toFinset_eq_of_perm _ _ hp
  · simp at h

private lemma all_n (P : List Nat → Bool) (l r : ST) (c : List Nat) :
    (ST.n l c r).states.all P = (l.states.all P && (P c && r.states.all P)) := by
  simp only [ST.states, List.all_append, List.all_cons]

-- one step of the merged search, its recursive calls answered by an oracle that is right on every live set
private lemma imp_of_lvl {k : Nat} {o : List Sig → Bool} {c : List Nat}
    (ho : ∀ w : List Sig, w.Nodup → ∀ l ≤ k, Restricted l 0 w.toFinset → o w = true)
    (h : (decide (c.map dec).Nodup && !(stepTest k 0 (c.map dec) o o)) = true) :
    Impossible (k+1) 0 (c.map dec) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  intro m hm hr
  have hs := reduced_step (S := k) hr hm h.1 rfl (fun w hw l hl hh => ho w hw l hl hh)
    (fun w hw l hl hh => ho w hw l hl hh)
  rw [h.2] at hs
  exact Bool.false_ne_true hs

private lemma ho_search (k : Nat) :
    ∀ w : List Sig, w.Nodup → ∀ l ≤ k, Restricted l 0 w.toFinset → search k 0 w = true :=
  fun w hw l hl h => search_complete h k hl w hw rfl

private lemma ho_tab {k : Nat} {t : ST} (ht : ∀ c ∈ t.states, Impossible k 0 (c.map dec)) :
    ∀ w : List Sig, w.Nodup → ∀ l ≤ k, Restricted l 0 w.toFinset → (!known t w) = true := by
  intro w _ l hl h
  cases hk : known t w
  · rfl
  · obtain ⟨c, hc, he⟩ := known_sound hk
    rw [← he] at h
    exact absurd h (ht c hc l hl)

-- budget 3: 23 live sets
def O2 : List Sig → Bool := search 2 0
def P3 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 2 0 (c.map dec) O2 O2)
def T3_1 : ST := (.n (.n (.n (.n (.n .e [0,33,64,110] .e) [0,33,64,111] .e) [0,37,64,105] (.n (.n .e [0,37,64,106] .e) [0,39,64,103] .e)) [0,40,64,102] (.n (.n (.n .e [2,37,65,104] .e) [2,38,64,104] .e) [2,38,65,103] (.n (.n .e [3,37,64,103] .e) [4,37,65,103] .e))) [6,33,40,62] (.n (.n (.n (.n .e [7,37,61,103] .e) [33,37,58,64] .e) [33,37,59,65] (.n (.n .e [33,38,57,65] .e) [33,40,52,64] .e)) [33,40,53,65] (.n (.n (.n .e [33,41,51,65] .e) [34,37,57,65] .e) [34,38,57,64] (.n (.n .e [34,40,51,65] .e) [34,41,51,64] .e))))
set_option maxHeartbeats 0 in
private theorem cT3_1 : T3_1.states.all P3 = true := by decide +kernel
def T3 : ST := T3_1
private theorem imp3 : ∀ c ∈ T3.states, Impossible 3 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 2) (o := O2) (ho_search 2) (List.all_eq_true.mp cT3_1 c hc)
-- budget 4: 282 live sets
def O3 : List Sig → Bool := fun w => !known T3 w
def P4 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 3 0 (c.map dec) O3 O3)
def T4_1 : ST := (.n (.n (.n (.n (.n (.n (.n (.n (.n .e [0,1,37,64,103] .e) [0,2,33,64,108] .e) [0,2,37,64,102] (.n .e [0,2,37,64,103] .e)) [0,2,37,64,104] (.n (.n .e [0,2,37,65,103] .e) [0,2,38,64,103] (.n .e [0,4,37,64,103] .e))) [0,5,37,61,103] (.n (.n (.n (.n .e [0,6,33,40,60] .e) [0,6,33,61,111] .e) [0,6,37,61,106] (.n .e [0,6,39,61,103] .e)) [0,6,40,61,102] (.n (.n .e [0,9,29,64,110] .e) [0,9,29,64,111] (.n .e [0,9,37,64,99] .e)))) [0,9,37,64,100] (.n (.n (.n (.n (.n .e [0,9,39,64,97] .e) [0,9,40,64,96] .e) [0,11,37,64,97] (.n .e [0,12,37,64,103] .e)) [0,13,25,64,110] (.n (.n .e [0,13,25,64,111] .e) [0,13,37,64,93] (.n .e [0,13,37,64,94] .e))) [0,13,39,64,91] (.n (.n (.n (.n .e [0,13,40,64,90] .e) [0,15,37,64,91] .e) [0,16,37,64,103] (.n .e [0,17,21,64,110] .e)) [0,17,21,64,111] (.n (.n .e [0,17,37,64,87] .e) [0,17,37,64,88] (.n .e [0,17,39,64,85] .e))))) [0,17,40,64,84] (.n (.n (.n (.n (.n (.n .e [0,19,37,64,85] .e) [0,20,37,64,103] .e) [0,21,37,64,81] (.n .e [0,21,37,64,82] .e)) [0,21,39,64,79] (.n (.n .e [0,21,40,64,78] .e) [0,23,37,64,79] (.n .e [0,24,37,64,103] .e))) [0,25,37,64,75] (.n (.n (.n (.n .e [0,25,37,64,76] .e) [0,25,39,64,73] .e) [0,25,40,64,72] (.n .e [0,27,37,64,73] .e)) [0,28,37,64,103] (.n (.n .e [0,29,37,64,69] .e) [0,29,37,64,70] (.n .e [0,29,39,64,67] .e)))) [0,29,40,64,66] (.n (.n (.n (.n (.n .e [0,31,37,64,67] .e) [0,32,37,64,103] .e) [0,33,37,54,64] (.n .e [0,33,37,55,64] .e)) [0,33,37,56,64] (.n (.n .e [0,33,37,57,64] .e) [0,33,37,57,65] (.n .e [0,33,37,59,64] .e))) [0,33,37,64,71] (.n (.n (.n .e [0,33,37,64,77] .e) [0,33,37,64,83] (.n .e [0,33,37,64,89] .e)) [0,33,37,64,95] (.n (.n .e [0,33,37,64,101] .e) [0,33,37,64,107] (.n .e [0,33,37,64,112] .e)))))) [0,33,38,57,64] (.n (.n (.n (.n (.n (.n (.n .e [0,33,39,51,64] .e) [0,33,40,50,64] .e) [0,33,40,51,64] (.n .e [0,33,40,51,65] .e)) [0,33,40,53,64] (.n (.n .e [0,33,40,57,64] .e) [0,33,40,64,67] (.n .e [0,33,40,64,73] .e))) [0,33,40,64,79] (.n (.n (.n (.n .e [0,33,40,64,85] .e) [0,33,40,64,91] .e) [0,33,40,64,97] (.n .e [0,33,40,64,103] .e)) [0,33,40,64,109] (.n (.n .e [0,33,40,64,112] .e) [0,33,41,51,64] (.n .e [0,34,37,57,64] .e)))) [0,34,40,51,64] (.n (.n (.n (.n (.n .e [0,35,37,51,64] .e) [0,36,37,64,103] .e) [0,37,40,64,103] (.n .e [0,37,42,48,106] .e)) [0,37,44,46,106] (.n (.n .e [0,37,57,64,103] .e) [0,37,64,71,103] (.n .e [0,37,64,77,103] .e))) [0,37,64,83,103] (.n (.n (.n (.n .e [0,37,64,89,103] .e) [0,37,64,95,103] .e) [0,37,64,101,103] (.n .e [0,37,64,103,107] .e)) [0,39,42,48,103] (.n (.n .e [0,39,44,46,103] .e) [2,6,33,37,62] (.n .e [2,6,37,63,104] .e))))) [2,6,38,61,104] (.n (.n (.n (.n (.n (.n .e [2,6,38,63,103] .e) [2,8,37,61,104] .e) [2,8,38,61,103] (.n .e [2,9,37,65,98] .e)) [2,9,38,64,98] (.n (.n .e [2,9,38,65,97] .e) [2,10,37,65,97] (.n .e [2,10,38,64,97] .e))) [2,13,37,65,92] (.n (.n (.n (.n .e [2,13,38,64,92] .e) [2,13,38,65,91] .e) [2,14,37,65,91] (.n .e [2,14,38,64,91] .e)) [2,17,37,65,86] (.n (.n .e [2,17,38,64,86] .e) [2,17,38,65,85] (.n .e [2,18,37,65,85] .e)))) [2,18,38,64,85] (.n (.n (.n (.n (.n .e [2,21,37,65,80] .e) [2,21,38,64,80] .e) [2,21,38,65,79] (.n .e [2,22,37,65,79] .e)) [2,22,38,64,79] (.n (.n .e [2,25,37,65,74] .e) [2,25,38,64,74] (.n .e [2,25,38,65,73] .e))) [2,26,37,65,73] (.n (.n (.n .e [2,26,38,64,73] .e) [2,29,37,65,68] (.n .e [2,29,38,64,68] .e)) [2,29,38,65,67] (.n (.n .e [2,30,37,65,67] .e) [2,30,38,64,67] (.n .e [2,33,37,52,64] .e))))))) [2,33,37,53,65] (.n (.n (.n (.n (.n (.n (.n (.n .e [2,33,38,51,65] .e) [2,33,38,53,64] .e) [2,34,37,51,65] (.n .e [2,34,38,51,64] .e)) [2,37,42,49,104] (.n (.n .e [2,37,43,48,104] .e) [2,37,44,47,104] (.n .e [2,37,45,46,104] .e))) [2,38,42,48,104] (.n (.n (.n (.n .e [2,38,42,49,103] .e) [2,38,43,48,103] .e) [2,38,44,46,104] (.n .e [2,38,44,47,103] .e)) [2,38,45,46,103] (.n (.n .e [3,6,37,61,103] .e) [3,9,37,64,97] (.n .e [3,13,37,64,91] .e)))) [3,17,37,64,85] (.n (.n (.n (.n (.n .e [3,21,37,64,79] .e) [3,25,37,64,73] .e) [3,29,37,64,67] (.n .e [3,33,37,51,64] .e)) [3,37,42,48,103] (.n (.n .e [3,37,44,46,103] .e) [4,6,37,63,103] (.n .e [4,8,37,61,103] .e))) [4,9,37,65,97] (.n (.n (.n (.n .e [4,10,37,64,97] .e) [4,13,37,65,91] .e) [4,14,37,64,91] (.n .e [4,17,37,65,85] .e)) [4,18,37,64,85] (.n (.n .e [4,21,37,65,79] .e) [4,22,37,64,79] (.n .e [4,25,37,65,73] .e))))) [4,26,37,64,73] (.n (.n (.n (.n (.n (.n .e [4,29,37,65,67] .e) [4,30,37,64,67] .e) [4,33,37,51,65] (.n .e [4,34,37,51,64] .e)) [4,37,42,49,103] (.n (.n .e [4,37,43,48,103] .e) [4,37,44,47,103] (.n .e [4,37,45,46,103] .e))) [6,9,29,40,62] (.n (.n (.n (.n .e [6,13,25,40,62] .e) [6,17,21,40,62] .e) [6,33,37,59,63] (.n .e [6,33,38,57,63] .e)) [6,33,40,52,61] (.n (.n .e [6,33,40,53,63] .e) [6,33,41,51,63] (.n .e [6,34,37,57,63] .e)))) [6,34,38,57,61] (.n (.n (.n (.n (.n .e [6,34,40,51,63] .e) [6,34,41,51,61] .e) [7,33,37,51,61] (.n .e [7,37,42,46,103] .e)) [8,33,37,59,61] (.n (.n .e [8,33,38,57,61] .e) [8,33,40,53,61] (.n .e [8,33,41,51,61] .e))) [8,34,37,57,61] (.n (.n (.n .e [8,34,40,51,61] .e) [9,29,37,58,64] (.n .e [9,29,37,59,65] .e)) [9,29,38,57,65] (.n (.n .e [9,29,40,52,64] .e) [9,29,40,53,65] (.n .e [9,29,41,51,65] .e)))))) [9,30,37,57,65] (.n (.n (.n (.n (.n (.n (.n .e [9,30,38,57,64] .e) [9,30,40,51,65] .e) [9,30,41,51,64] (.n .e [10,29,37,57,65] .e)) [10,29,38,57,64] (.n (.n .e [10,29,40,51,65] .e) [10,29,41,51,64] (.n .e [10,30,37,57,64] .e))) [10,30,40,51,64] (.n (.n (.n (.n .e [13,25,37,58,64] .e) [13,25,37,59,65] .e) [13,25,38,57,65] (.n .e [13,25,40,52,64] .e)) [13,25,40,53,65] (.n (.n .e [13,25,41,51,65] .e) [13,26,37,57,65] (.n .e [13,26,38,57,64] .e)))) [13,26,40,51,65] (.n (.n (.n (.n (.n .e [13,26,41,51,64] .e) [14,25,37,57,65] .e) [14,25,38,57,64] (.n .e [14,25,40,51,65] .e)) [14,25,41,51,64] (.n (.n .e [14,26,37,57,64] .e) [14,26,40,51,64] (.n .e [17,21,37,58,64] .e))) [17,21,37,59,65] (.n (.n (.n .e [17,21,38,57,65] .e) [17,21,40,52,64] (.n .e [17,21,40,53,65] .e)) [17,21,41,51,65] (.n (.n .e [17,22,37,57,65] .e) [17,22,38,57,64] (.n .e [17,22,40,51,65] .e))))) [17,22,41,51,64] (.n (.n (.n (.n (.n (.n .e [18,21,37,57,65] .e) [18,21,38,57,64] .e) [18,21,40,51,65] (.n .e [18,21,41,51,64] .e)) [18,22,37,57,64] (.n (.n .e [18,22,40,51,64] .e) [33,37,42,49,59] (.n .e [33,37,43,48,59] .e))) [33,37,44,47,59] (.n (.n (.n (.n .e [33,37,45,46,59] .e) [33,38,42,49,57] .e) [33,38,43,48,57] (.n .e [33,38,44,47,57] .e)) [33,38,45,46,57] (.n (.n .e [33,40,42,49,53] .e) [33,40,43,48,53] (.n .e [33,40,44,47,53] .e)))) [33,40,45,46,53] (.n (.n (.n (.n (.n .e [33,41,42,49,51] .e) [33,41,43,48,51] .e) [33,41,44,47,51] (.n .e [33,41,45,46,51] .e)) [34,37,42,49,57] (.n (.n .e [34,37,43,48,57] .e) [34,37,44,47,57] (.n .e [34,37,45,46,57] .e))) [34,38,42,48,57] (.n (.n (.n .e [34,38,44,46,57] .e) [34,40,42,49,51] (.n .e [34,40,43,48,51] .e)) [34,40,44,47,51] (.n (.n .e [34,40,45,46,51] .e) [34,41,42,48,51] (.n .e [34,41,44,46,51] .e))))))))
set_option maxHeartbeats 0 in
private theorem cT4_1 : T4_1.states.all P4 = true := by decide +kernel
def T4 : ST := T4_1
private theorem imp4 : ∀ c ∈ T4.states, Impossible 4 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 3) (o := O3) (ho_tab imp3) (List.all_eq_true.mp cT4_1 c hc)
-- budget 5: 1147 live sets
def O4 : List Sig → Bool := fun w => !known T4 w
def P5 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 4 0 (c.map dec) O4 O4)
def T5_4 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [0,1,6,37,61,103] .e) [0,1,9,37,64,97] .e) [0,1,13,37,64,91] (.n .e [0,1,17,37,64,85] .e)) [0,1,21,37,64,79] (.n (.n .e [0,1,25,37,64,73] .e) [0,1,29,37,64,67] (.n .e [0,1,33,37,51,64] .e))) [0,1,37,42,48,103] (.n (.n (.n (.n .e [0,1,37,44,46,103] .e) [0,2,6,33,37,60] .e) [0,2,6,33,61,108] (.n .e [0,2,6,37,61,102] .e)) [0,2,6,37,61,103] (.n (.n .e [0,2,6,37,61,104] .e) [0,2,6,37,63,103] (.n .e [0,2,6,37,64,103] .e)))) [0,2,6,38,61,103] (.n (.n (.n (.n (.n .e [0,2,8,37,61,103] .e) [0,2,9,29,64,108] .e) [0,2,9,37,64,96] (.n .e [0,2,9,37,64,97] .e)) [0,2,9,37,64,98] (.n (.n .e [0,2,9,37,64,103] .e) [0,2,9,37,65,97] (.n .e [0,2,9,38,64,97] .e))) [0,2,10,37,64,97] (.n (.n (.n (.n .e [0,2,13,25,64,108] .e) [0,2,13,37,64,90] .e) [0,2,13,37,64,91] (.n .e [0,2,13,37,64,92] .e)) [0,2,13,37,64,103] (.n (.n .e [0,2,13,37,65,91] .e) [0,2,13,38,64,91] (.n .e [0,2,14,37,64,91] .e))))) [0,2,17,21,64,108] (.n (.n (.n (.n (.n (.n .e [0,2,17,37,64,84] .e) [0,2,17,37,64,85] .e) [0,2,17,37,64,86] (.n .e [0,2,17,37,64,91] .e)) [0,2,17,37,64,97] (.n (.n .e [0,2,17,37,64,103] .e) [0,2,17,37,65,85] (.n .e [0,2,17,38,64,85] .e))) [0,2,18,37,64,85] (.n (.n (.n (.n .e [0,2,21,37,64,78] .e) [0,2,21,37,64,79] .e) [0,2,21,37,64,80] (.n .e [0,2,21,37,64,103] .e)) [0,2,21,37,65,79] (.n (.n .e [0,2,21,38,64,79] .e) [0,2,22,37,64,79] (.n .e [0,2,25,37,64,72] .e)))) [0,2,25,37,64,73] (.n (.n (.n (.n (.n .e [0,2,25,37,64,74] .e) [0,2,25,37,64,79] .e) [0,2,25,37,64,97] (.n .e [0,2,25,37,64,103] .e)) [0,2,25,37,65,73] (.n (.n .e [0,2,25,38,64,73] .e) [0,2,26,37,64,73] (.n .e [0,2,29,37,64,66] .e))) [0,2,29,37,64,67] (.n (.n (.n (.n .e [0,2,29,37,64,68] .e) [0,2,29,37,64,79] .e) [0,2,29,37,64,91] (.n .e [0,2,29,37,64,103] .e)) [0,2,29,37,65,67] (.n (.n .e [0,2,29,38,64,67] .e) [0,2,30,37,64,67] (.n .e [0,2,33,37,50,64] .e)))))) [0,2,33,37,51,64] (.n (.n (.n (.n (.n (.n (.n .e [0,2,33,37,51,65] .e) [0,2,33,37,53,64] .e) [0,2,33,37,57,64] (.n .e [0,2,33,37,64,67] .e)) [0,2,33,37,64,73] (.n (.n .e [0,2,33,37,64,79] .e) [0,2,33,37,64,85] (.n .e [0,2,33,37,64,91] .e))) [0,2,33,37,64,97] (.n (.n (.n (.n .e [0,2,33,37,64,103] .e) [0,2,33,37,64,109] .e) [0,2,33,38,51,64] (.n .e [0,2,33,40,51,64] .e)) [0,2,34,37,51,64] (.n (.n .e [0,2,37,42,48,103] .e) [0,2,37,42,48,104] (.n .e [0,2,37,42,49,103] .e)))) [0,2,37,42,64,103] (.n (.n (.n (.n (.n .e [0,2,37,43,48,103] .e) [0,2,37,44,46,103] .e) [0,2,37,44,46,104] (.n .e [0,2,37,44,47,103] .e)) [0,2,37,44,48,103] (.n (.n .e [0,2,37,44,61,103] .e) [0,2,37,44,64,103] (.n .e [0,2,37,45,46,103] .e))) [0,2,37,46,64,103] (.n (.n (.n (.n .e [0,2,37,48,61,103] .e) [0,2,37,48,64,103] .e) [0,2,37,51,64,103] (.n .e [0,2,37,61,64,103] .e)) [0,2,37,64,67,97] (.n (.n .e [0,2,37,64,67,103] .e) [0,2,37,64,73,91] (.n .e [0,2,37,64,73,103] .e))))) [0,2,37,64,79,85] (.n (.n (.n (.n (.n (.n .e [0,2,37,64,79,91] .e) [0,2,37,64,79,97] .e) [0,2,37,64,79,103] (.n .e [0,2,37,64,85,103] .e)) [0,2,37,64,91,97] (.n (.n .e [0,2,37,64,91,103] .e) [0,2,37,64,97,103] (.n .e [0,2,37,64,103] .e))) [0,2,38,42,48,103] (.n (.n (.n (.n .e [0,2,38,44,46,103] .e) [0,4,6,37,61,103] .e) [0,4,9,37,64,97] (.n .e [0,4,13,37,64,91] .e)) [0,4,17,37,64,85] (.n (.n .e [0,4,21,37,64,79] .e) [0,4,25,37,64,73] (.n .e [0,4,29,37,64,67] .e)))) [0,4,33,37,51,64] (.n (.n (.n (.n (.n .e [0,4,37,42,48,103] .e) [0,4,37,44,46,103] .e) [0,5,33,37,51,61] (.n .e [0,5,37,42,46,103] .e)) [0,6,9,29,40,60] (.n (.n .e [0,6,9,29,61,111] .e) [0,6,9,37,61,100] (.n .e [0,6,9,39,61,97] .e))) [0,6,9,40,61,96] (.n (.n (.n (.n .e [0,6,11,37,61,97] .e) [0,6,12,37,61,103] .e) [0,6,13,25,40,60] (.n .e [0,6,13,25,61,111] .e)) [0,6,13,37,61,94] (.n (.n .e [0,6,13,39,61,91] .e) [0,6,13,40,61,90] (.n .e [0,6,15,37,61,91] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_4 : T5_4.states.all P5 = true := by decide +kernel
def T5_5 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [0,6,17,21,40,60] .e) [0,6,17,21,61,111] .e) [0,6,17,37,61,88] (.n .e [0,6,17,39,61,85] .e)) [0,6,17,40,61,84] (.n (.n .e [0,6,19,37,61,85] .e) [0,6,20,37,61,103] (.n .e [0,6,21,37,61,82] .e))) [0,6,21,39,61,79] (.n (.n (.n (.n .e [0,6,21,40,61,78] .e) [0,6,23,37,61,79] .e) [0,6,24,37,61,103] (.n .e [0,6,25,37,61,76] .e)) [0,6,25,39,61,73] (.n (.n .e [0,6,25,40,61,72] .e) [0,6,27,37,61,73] (.n .e [0,6,28,37,61,103] .e)))) [0,6,29,37,61,70] (.n (.n (.n (.n (.n .e [0,6,29,39,61,67] .e) [0,6,29,40,61,66] .e) [0,6,31,37,61,67] (.n .e [0,6,32,37,61,103] .e)) [0,6,33,37,55,61] (.n (.n .e [0,6,33,37,56,61] .e) [0,6,33,37,57,61] (.n .e [0,6,33,37,57,63] .e))) [0,6,33,37,57,64] (.n (.n (.n (.n .e [0,6,33,37,59,61] .e) [0,6,33,37,61,71] .e) [0,6,33,37,61,77] (.n .e [0,6,33,37,61,83] .e)) [0,6,33,37,61,89] (.n (.n .e [0,6,33,37,61,95] .e) [0,6,33,37,61,101] (.n .e [0,6,33,37,61,107] .e))))) [0,6,33,37,61,112] (.n (.n (.n (.n (.n (.n .e [0,6,33,38,57,61] .e) [0,6,33,39,51,61] .e) [0,6,33,40,50,61] (.n .e [0,6,33,40,51,61] .e)) [0,6,33,40,51,63] (.n (.n .e [0,6,33,40,51,64] .e) [0,6,33,40,53,61] (.n .e [0,6,33,40,57,61] .e))) [0,6,33,40,61,67] (.n (.n (.n (.n .e [0,6,33,40,61,73] .e) [0,6,33,40,61,79] .e) [0,6,33,40,61,85] (.n .e [0,6,33,40,61,91] .e)) [0,6,33,40,61,97] (.n (.n .e [0,6,33,40,61,103] .e) [0,6,33,40,61,109] (.n .e [0,6,33,40,61,112] .e)))) [0,6,33,41,51,61] (.n (.n (.n (.n (.n .e [0,6,34,37,57,61] .e) [0,6,34,40,51,61] .e) [0,6,35,37,51,61] (.n .e [0,6,36,37,61,103] .e)) [0,6,37,40,61,103] (.n (.n .e [0,6,37,42,46,106] .e) [0,6,37,57,61,103] (.n .e [0,6,37,61,71,103] .e))) [0,6,37,61,77,103] (.n (.n (.n (.n .e [0,6,37,61,83,103] .e) [0,6,37,61,89,103] .e) [0,6,37,61,95,103] (.n .e [0,6,37,61,101,103] .e)) [0,6,37,61,103,107] (.n (.n .e [0,6,39,42,46,103] .e) [0,8,33,37,57,61] (.n .e [0,8,33,40,51,61] .e)))))) [0,9,12,37,64,97] (.n (.n (.n (.n (.n (.n (.n .e [0,9,13,21,64,110] .e) [0,9,13,21,64,111] .e) [0,9,13,37,64,87] (.n .e [0,9,13,37,64,88] .e)) [0,9,13,39,64,85] (.n (.n .e [0,9,13,40,64,84] .e) [0,9,15,37,64,85] (.n .e [0,9,16,37,64,97] .e))) [0,9,21,37,64,75] (.n (.n (.n (.n .e [0,9,21,37,64,76] .e) [0,9,21,39,64,73] .e) [0,9,21,40,64,72] (.n .e [0,9,23,37,64,73] .e)) [0,9,24,37,64,97] (.n (.n .e [0,9,29,37,54,64] .e) [0,9,29,37,55,64] (.n .e [0,9,29,37,56,64] .e)))) [0,9,29,37,57,64] (.n (.n (.n (.n (.n .e [0,9,29,37,57,65] .e) [0,9,29,37,59,64] .e) [0,9,29,37,64,71] (.n .e [0,9,29,37,64,77] .e)) [0,9,29,37,64,89] (.n (.n .e [0,9,29,37,64,101] .e) [0,9,29,37,64,112] (.n .e [0,9,29,38,57,64] .e))) [0,9,29,39,51,64] (.n (.n (.n (.n .e [0,9,29,40,50,64] .e) [0,9,29,40,51,64] .e) [0,9,29,40,51,65] (.n .e [0,9,29,40,53,64] .e)) [0,9,29,40,57,64] (.n (.n .e [0,9,29,40,64,67] .e) [0,9,29,40,64,73] (.n .e [0,9,29,40,64,85] .e))))) [0,9,29,40,64,97] (.n (.n (.n (.n (.n (.n .e [0,9,29,40,64,109] .e) [0,9,29,40,64,112] .e) [0,9,29,41,51,64] (.n .e [0,9,30,37,57,64] .e)) [0,9,30,40,51,64] (.n (.n .e [0,9,31,37,51,64] .e) [0,9,32,37,64,97] (.n .e [0,9,33,37,57,64] .e))) [0,9,33,40,51,64] (.n (.n (.n (.n .e [0,9,37,40,64,97] .e) [0,9,37,42,48,100] .e) [0,9,37,44,46,100] (.n .e [0,9,37,57,64,97] .e)) [0,9,37,64,77,97] (.n (.n .e [0,9,37,64,89,97] .e) [0,9,37,64,97,101] (.n .e [0,9,39,42,48,97] .e)))) [0,9,39,44,46,97] (.n (.n (.n (.n (.n .e [0,10,29,37,57,64] .e) [0,10,29,40,51,64] .e) [0,11,13,37,64,85] (.n .e [0,11,21,37,64,73] .e)) [0,11,29,37,51,64] (.n (.n .e [0,11,37,42,48,97] .e) [0,11,37,44,46,97] (.n .e [0,12,13,37,64,91] .e))) [0,12,17,37,64,85] (.n (.n (.n .e [0,12,21,37,64,79] .e) [0,12,25,37,64,73] (.n .e [0,12,29,37,64,67] .e)) [0,12,33,37,51,64] (.n (.n .e [0,12,37,42,48,103] .e) [0,12,37,44,46,103] (.n .e [0,13,16,37,64,91] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_5 : T5_5.states.all P5 = true := by decide +kernel
def T5_3 : ST := .n T5_4 [0,6,16,37,61,103] T5_5
set_option maxHeartbeats 0 in
private theorem cT5_3 : T5_3.states.all P5 = true := by
  unfold T5_3; rw [all_n, cT5_4, cT5_5] <;> decide +kernel
def T5_7 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [0,13,21,37,64,70] .e) [0,13,21,39,64,67] .e) [0,13,21,40,64,66] (.n .e [0,13,23,37,64,67] .e)) [0,13,24,37,64,91] (.n (.n .e [0,13,25,37,54,64] .e) [0,13,25,37,55,64] (.n .e [0,13,25,37,56,64] .e))) [0,13,25,37,57,64] (.n (.n (.n (.n .e [0,13,25,37,57,65] .e) [0,13,25,37,59,64] .e) [0,13,25,37,64,71] (.n .e [0,13,25,37,64,77] .e)) [0,13,25,37,64,89] (.n (.n .e [0,13,25,37,64,95] .e) [0,13,25,37,64,112] (.n .e [0,13,25,38,57,64] .e)))) [0,13,25,39,51,64] (.n (.n (.n (.n (.n .e [0,13,25,40,50,64] .e) [0,13,25,40,51,64] .e) [0,13,25,40,51,65] (.n .e [0,13,25,40,53,64] .e)) [0,13,25,40,57,64] (.n (.n .e [0,13,25,40,64,67] .e) [0,13,25,40,64,73] (.n .e [0,13,25,40,64,85] .e))) [0,13,25,40,64,91] (.n (.n (.n (.n .e [0,13,25,40,64,109] .e) [0,13,25,40,64,112] .e) [0,13,25,41,51,64] (.n .e [0,13,26,37,57,64] .e)) [0,13,26,40,51,64] (.n (.n .e [0,13,27,37,51,64] .e) [0,13,28,37,64,91] (.n .e [0,13,33,37,57,64] .e))))) [0,13,33,40,51,64] (.n (.n (.n (.n (.n (.n .e [0,13,37,40,64,91] .e) [0,13,37,42,48,94] .e) [0,13,37,44,46,94] (.n .e [0,13,37,57,64,91] .e)) [0,13,37,64,71,91] (.n (.n .e [0,13,37,64,89,91] .e) [0,13,37,64,91,95] (.n .e [0,13,39,42,48,91] .e))) [0,13,39,44,46,91] (.n (.n (.n (.n .e [0,14,25,37,57,64] .e) [0,14,25,40,51,64] .e) [0,15,21,37,64,67] (.n .e [0,15,25,37,51,64] .e)) [0,15,37,42,48,91] (.n (.n .e [0,15,37,44,46,91] .e) [0,16,17,37,64,85] (.n .e [0,16,21,37,64,79] .e)))) [0,16,25,37,64,73] (.n (.n (.n (.n (.n .e [0,16,29,37,64,67] .e) [0,16,33,37,51,64] .e) [0,16,37,42,48,103] (.n .e [0,16,37,44,46,103] .e)) [0,17,20,37,64,85] (.n (.n .e [0,17,21,37,54,64] .e) [0,17,21,37,55,64] (.n .e [0,17,21,37,56,64] .e))) [0,17,21,37,57,64] (.n (.n (.n (.n .e [0,17,21,37,57,65] .e) [0,17,21,37,59,64] .e) [0,17,21,37,64,71] (.n .e [0,17,21,37,64,77] .e)) [0,17,21,37,64,83] (.n (.n .e [0,17,21,37,64,89] .e) [0,17,21,37,64,112] (.n .e [0,17,21,38,57,64] .e)))))) [0,17,21,39,51,64] (.n (.n (.n (.n (.n (.n (.n .e [0,17,21,40,50,64] .e) [0,17,21,40,51,64] .e) [0,17,21,40,51,65] (.n .e [0,17,21,40,53,64] .e)) [0,17,21,40,57,64] (.n (.n .e [0,17,21,40,64,67] .e) [0,17,21,40,64,73] (.n .e [0,17,21,40,64,79] .e))) [0,17,21,40,64,85] (.n (.n (.n (.n .e [0,17,21,40,64,109] .e) [0,17,21,40,64,112] .e) [0,17,21,41,51,64] (.n .e [0,17,22,37,57,64] .e)) [0,17,22,40,51,64] (.n (.n .e [0,17,23,37,51,64] .e) [0,17,24,37,64,85] (.n .e [0,17,25,37,57,64] .e)))) [0,17,25,40,51,64] (.n (.n (.n (.n (.n .e [0,17,29,37,57,64] .e) [0,17,29,40,51,64] .e) [0,17,33,37,57,64] (.n .e [0,17,33,40,51,64] .e)) [0,17,37,40,64,85] (.n (.n .e [0,17,37,42,48,88] .e) [0,17,37,44,46,88] (.n .e [0,17,37,57,64,85] .e))) [0,17,37,64,85,89] (.n (.n (.n (.n .e [0,17,39,42,48,85] .e) [0,17,39,44,46,85] .e) [0,18,21,37,57,64] (.n .e [0,18,21,40,51,64] .e)) [0,19,21,37,51,64] (.n (.n .e [0,19,37,42,48,85] .e) [0,19,37,44,46,85] (.n .e [0,20,21,37,64,79] .e))))) [0,20,33,37,51,64] (.n (.n (.n (.n (.n (.n .e [0,20,37,42,48,103] .e) [0,20,37,44,46,103] .e) [0,21,24,37,64,79] (.n .e [0,21,33,37,57,64] .e)) [0,21,33,40,51,64] (.n (.n .e [0,21,37,40,64,79] .e) [0,21,37,42,48,82] (.n .e [0,21,37,44,46,82] .e))) [0,21,37,57,64,79] (.n (.n (.n (.n .e [0,21,37,64,71,79] .e) [0,21,37,64,77,79] .e) [0,21,37,64,79,83] (.n .e [0,21,39,42,48,79] .e)) [0,21,39,44,46,79] (.n (.n .e [0,23,37,42,48,79] .e) [0,23,37,44,46,79] (.n .e [0,24,25,37,64,73] .e)))) [0,24,29,37,64,67] (.n (.n (.n (.n (.n .e [0,24,33,37,51,64] .e) [0,24,37,42,48,103] .e) [0,24,37,44,46,103] (.n .e [0,25,28,37,64,73] .e)) [0,25,29,37,57,64] (.n (.n .e [0,25,29,40,51,64] .e) [0,25,33,37,57,64] (.n .e [0,25,33,40,51,64] .e))) [0,25,37,40,64,73] (.n (.n (.n (.n .e [0,25,37,42,48,76] .e) [0,25,37,44,46,76] .e) [0,25,37,57,64,73] (.n .e [0,25,37,64,73,77] .e)) [0,25,39,42,48,73] (.n (.n .e [0,25,39,44,46,73] .e) [0,27,37,42,48,73] (.n .e [0,27,37,44,46,73] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_7 : T5_7.states.all P5 = true := by decide +kernel
def T5_8 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [0,28,37,42,48,103] .e) [0,28,37,44,46,103] .e) [0,29,32,37,64,67] (.n .e [0,29,33,37,57,64] .e)) [0,29,33,40,51,64] (.n (.n .e [0,29,37,40,64,67] .e) [0,29,37,42,48,70] (.n .e [0,29,37,44,46,70] .e))) [0,29,37,57,64,67] (.n (.n (.n (.n .e [0,29,37,64,67,71] .e) [0,29,39,42,48,67] .e) [0,29,39,44,46,67] (.n .e [0,31,37,42,48,67] .e)) [0,31,37,44,46,67] (.n (.n .e [0,32,33,37,51,64] .e) [0,32,37,42,48,103] (.n .e [0,32,37,44,46,103] .e)))) [0,33,36,37,51,64] (.n (.n (.n (.n (.n .e [0,33,37,40,51,64] .e) [0,33,37,42,48,55] .e) [0,33,37,42,48,57] (.n .e [0,33,37,42,48,59] .e)) [0,33,37,42,48,71] (.n (.n .e [0,33,37,42,48,77] .e) [0,33,37,42,48,83] (.n .e [0,33,37,42,48,89] .e))) [0,33,37,42,48,95] (.n (.n (.n (.n .e [0,33,37,42,48,101] .e) [0,33,37,42,48,107] .e) [0,33,37,42,48,112] (.n .e [0,33,37,42,49,57] .e)) [0,33,37,42,57,64] (.n (.n .e [0,33,37,43,48,57] .e) [0,33,37,44,46,55] (.n .e [0,33,37,44,46,57] .e))))) [0,33,37,44,46,59] (.n (.n (.n (.n (.n (.n .e [0,33,37,44,46,71] .e) [0,33,37,44,46,77] .e) [0,33,37,44,46,83] (.n .e [0,33,37,44,46,89] .e)) [0,33,37,44,46,95] (.n (.n .e [0,33,37,44,46,101] .e) [0,33,37,44,46,107] (.n .e [0,33,37,44,46,112] .e))) [0,33,37,44,47,57] (.n (.n (.n (.n .e [0,33,37,44,48,57] .e) [0,33,37,44,57,61] .e) [0,33,37,44,57,64] (.n .e [0,33,37,45,46,57] .e)) [0,33,37,46,57,64] (.n (.n .e [0,33,37,48,57,61] .e) [0,33,37,48,57,64] (.n .e [0,33,37,51,57,64] .e)))) [0,33,37,57,61,64] (.n (.n (.n (.n (.n .e [0,33,37,57,64] .e) [0,33,38,42,48,57] .e) [0,33,38,44,46,57] (.n .e [0,33,39,42,48,51] .e)) [0,33,39,44,46,51] (.n (.n .e [0,33,40,42,48,51] .e) [0,33,40,42,48,53] (.n .e [0,33,40,42,48,57] .e))) [0,33,40,42,48,67] (.n (.n (.n (.n .e [0,33,40,42,48,73] .e) [0,33,40,42,48,79] .e) [0,33,40,42,48,85] (.n .e [0,33,40,42,48,91] .e)) [0,33,40,42,48,97] (.n (.n .e [0,33,40,42,48,103] .e) [0,33,40,42,48,109] (.n .e [0,33,40,42,48,112] .e)))))) [0,33,40,42,49,51] (.n (.n (.n (.n (.n (.n (.n .e [0,33,40,42,51,64] .e) [0,33,40,43,48,51] .e) [0,33,40,44,46,51] (.n .e [0,33,40,44,46,53] .e)) [0,33,40,44,46,57] (.n (.n .e [0,33,40,44,46,67] .e) [0,33,40,44,46,73] (.n .e [0,33,40,44,46,79] .e))) [0,33,40,44,46,85] (.n (.n (.n (.n .e [0,33,40,44,46,91] .e) [0,33,40,44,46,97] .e) [0,33,40,44,46,103] (.n .e [0,33,40,44,46,109] .e)) [0,33,40,44,46,112] (.n (.n .e [0,33,40,44,47,51] .e) [0,33,40,44,48,51] (.n .e [0,33,40,44,51,61] .e)))) [0,33,40,44,51,64] (.n (.n (.n (.n (.n .e [0,33,40,45,46,51] .e) [0,33,40,46,51,64] .e) [0,33,40,48,51,61] (.n .e [0,33,40,48,51,64] .e)) [0,33,40,51,61,64] (.n (.n .e [0,33,40,51,64] .e) [0,33,41,42,48,51] (.n .e [0,33,41,44,46,51] .e))) [0,34,37,42,48,57] (.n (.n (.n (.n .e [0,34,37,44,46,57] .e) [0,34,40,42,48,51] .e) [0,34,40,44,46,51] (.n .e [0,35,37,42,48,51] .e)) [0,35,37,44,46,51] (.n (.n .e [0,36,37,42,48,103] .e) [0,36,37,44,46,103] (.n .e [0,37,40,42,48,103] .e))))) [0,37,40,44,46,103] (.n (.n (.n (.n (.n (.n .e [0,37,42,48,57,103] .e) [0,37,42,48,71,103] .e) [0,37,42,48,77,103] (.n .e [0,37,42,48,83,103] .e)) [0,37,42,48,89,103] (.n (.n .e [0,37,42,48,95,103] .e) [0,37,42,48,101,103] (.n .e [0,37,42,48,103,107] .e))) [0,37,44,46,57,103] (.n (.n (.n (.n .e [0,37,44,46,71,103] .e) [0,37,44,46,77,103] .e) [0,37,44,46,83,103] (.n .e [0,37,44,46,89,103] .e)) [0,37,44,46,95,103] (.n (.n .e [0,37,44,46,101,103] .e) [0,37,44,46,103,107] (.n .e [2,6,9,29,37,62] .e)))) [2,6,9,37,63,98] (.n (.n (.n (.n (.n .e [2,6,9,38,61,98] .e) [2,6,9,38,63,97] .e) [2,6,10,37,63,97] (.n .e [2,6,10,38,61,97] .e)) [2,6,13,25,37,62] (.n (.n .e [2,6,13,37,63,92] .e) [2,6,13,38,61,92] (.n .e [2,6,13,38,63,91] .e))) [2,6,14,37,63,91] (.n (.n (.n .e [2,6,14,38,61,91] .e) [2,6,17,21,37,62] (.n .e [2,6,17,37,63,86] .e)) [2,6,17,38,61,86] (.n (.n .e [2,6,17,38,63,85] .e) [2,6,18,37,63,85] (.n .e [2,6,18,38,61,85] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_8 : T5_8.states.all P5 = true := by decide +kernel
def T5_6 : ST := .n T5_7 [0,28,33,37,51,64] T5_8
set_option maxHeartbeats 0 in
private theorem cT5_6 : T5_6.states.all P5 = true := by
  unfold T5_6; rw [all_n, cT5_7, cT5_8] <;> decide +kernel
def T5_2 : ST := .n T5_3 [0,13,21,37,64,69] T5_6
set_option maxHeartbeats 0 in
private theorem cT5_2 : T5_2.states.all P5 = true := by
  unfold T5_2; rw [all_n, cT5_3, cT5_6] <;> decide +kernel
def T5_11 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [2,6,21,38,61,80] .e) [2,6,21,38,63,79] .e) [2,6,22,37,63,79] (.n .e [2,6,22,38,61,79] .e)) [2,6,25,37,63,74] (.n (.n .e [2,6,25,38,61,74] .e) [2,6,25,38,63,73] (.n .e [2,6,26,37,63,73] .e))) [2,6,26,38,61,73] (.n (.n (.n (.n .e [2,6,29,37,63,68] .e) [2,6,29,38,61,68] .e) [2,6,29,38,63,67] (.n .e [2,6,30,37,63,67] .e)) [2,6,30,38,61,67] (.n (.n .e [2,6,33,37,52,61] .e) [2,6,33,37,53,63] (.n .e [2,6,33,38,51,63] .e)))) [2,6,33,38,53,61] (.n (.n (.n (.n (.n .e [2,6,34,37,51,63] .e) [2,6,34,38,51,61] .e) [2,6,37,42,47,104] (.n .e [2,6,37,43,46,104] .e)) [2,6,37,43,47,103] (.n (.n .e [2,6,38,42,46,104] .e) [2,6,38,42,47,103] (.n .e [2,6,38,43,46,103] .e))) [2,8,9,37,61,98] (.n (.n (.n (.n .e [2,8,9,38,61,97] .e) [2,8,10,37,61,97] .e) [2,8,13,37,61,92] (.n .e [2,8,13,38,61,91] .e)) [2,8,14,37,61,91] (.n (.n .e [2,8,17,37,61,86] .e) [2,8,17,38,61,85] (.n .e [2,8,18,37,61,85] .e))))) [2,8,21,37,61,80] (.n (.n (.n (.n (.n (.n .e [2,8,21,38,61,79] .e) [2,8,22,37,61,79] .e) [2,8,25,37,61,74] (.n .e [2,8,25,38,61,73] .e)) [2,8,26,37,61,73] (.n (.n .e [2,8,29,37,61,68] .e) [2,8,29,38,61,67] (.n .e [2,8,30,37,61,67] .e))) [2,8,33,37,53,61] (.n (.n (.n (.n .e [2,8,33,38,51,61] .e) [2,8,34,37,51,61] .e) [2,8,37,42,46,104] (.n .e [2,8,38,42,46,103] .e)) [2,9,13,37,65,86] (.n (.n .e [2,9,13,38,64,86] .e) [2,9,13,38,65,85] (.n .e [2,9,14,37,65,85] .e)))) [2,9,14,38,64,85] (.n (.n (.n (.n (.n .e [2,9,21,37,65,74] .e) [2,9,21,38,64,74] .e) [2,9,21,38,65,73] (.n .e [2,9,22,37,65,73] .e)) [2,9,22,38,64,73] (.n (.n .e [2,9,29,37,52,64] .e) [2,9,29,37,53,65] (.n .e [2,9,29,38,51,65] .e))) [2,9,29,38,53,64] (.n (.n (.n (.n .e [2,9,30,37,51,65] .e) [2,9,30,38,51,64] .e) [2,9,37,42,49,98] (.n .e [2,9,37,43,48,98] .e)) [2,9,37,44,47,98] (.n (.n .e [2,9,37,45,46,98] .e) [2,9,38,42,48,98] (.n .e [2,9,38,42,49,97] .e)))))) [2,9,38,43,48,97] (.n (.n (.n (.n (.n (.n (.n .e [2,9,38,44,46,98] .e) [2,9,38,44,47,97] .e) [2,9,38,45,46,97] (.n .e [2,10,13,37,65,85] .e)) [2,10,13,38,64,85] (.n (.n .e [2,10,14,37,64,85] .e) [2,10,21,37,65,73] (.n .e [2,10,21,38,64,73] .e))) [2,10,22,37,64,73] (.n (.n (.n (.n .e [2,10,29,37,51,65] .e) [2,10,29,38,51,64] .e) [2,10,30,37,51,64] (.n .e [2,10,37,42,49,97] .e)) [2,10,37,43,48,97] (.n (.n .e [2,10,37,44,47,97] .e) [2,10,37,45,46,97] (.n .e [2,10,38,42,48,97] .e)))) [2,10,38,44,46,97] (.n (.n (.n (.n (.n .e [2,13,21,37,65,68] .e) [2,13,21,38,64,68] .e) [2,13,21,38,65,67] (.n .e [2,13,22,37,65,67] .e)) [2,13,22,38,64,67] (.n (.n .e [2,13,25,37,52,64] .e) [2,13,25,37,53,65] (.n .e [2,13,25,38,51,65] .e))) [2,13,25,38,53,64] (.n (.n (.n (.n .e [2,13,26,37,51,65] .e) [2,13,26,38,51,64] .e) [2,13,37,42,49,92] (.n .e [2,13,37,43,48,92] .e)) [2,13,37,44,47,92] (.n (.n .e [2,13,37,45,46,92] .e) [2,13,38,42,48,92] (.n .e [2,13,38,42,49,91] .e))))) [2,13,38,43,48,91] (.n (.n (.n (.n (.n (.n .e [2,13,38,44,46,92] .e) [2,13,38,44,47,91] .e) [2,13,38,45,46,91] (.n .e [2,14,21,37,65,67] .e)) [2,14,21,38,64,67] (.n (.n .e [2,14,22,37,64,67] .e) [2,14,25,37,51,65] (.n .e [2,14,25,38,51,64] .e))) [2,14,26,37,51,64] (.n (.n (.n (.n .e [2,14,37,42,49,91] .e) [2,14,37,43,48,91] .e) [2,14,37,44,47,91] (.n .e [2,14,37,45,46,91] .e)) [2,14,38,42,48,91] (.n (.n .e [2,14,38,44,46,91] .e) [2,17,21,37,52,64] (.n .e [2,17,21,37,53,65] .e)))) [2,17,21,38,51,65] (.n (.n (.n (.n (.n .e [2,17,21,38,53,64] .e) [2,17,22,37,51,65] .e) [2,17,22,38,51,64] (.n .e [2,17,37,42,49,86] .e)) [2,17,37,43,48,86] (.n (.n .e [2,17,37,44,47,86] .e) [2,17,37,45,46,86] (.n .e [2,17,38,42,48,86] .e))) [2,17,38,42,49,85] (.n (.n (.n (.n .e [2,17,38,43,48,85] .e) [2,17,38,44,46,86] .e) [2,17,38,44,47,85] (.n .e [2,17,38,45,46,85] .e)) [2,18,21,37,51,65] (.n (.n .e [2,18,21,38,51,64] .e) [2,18,22,37,51,64] (.n .e [2,18,37,42,49,85] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_11 : T5_11.states.all P5 = true := by decide +kernel
def T5_12 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [2,18,37,44,47,85] .e) [2,18,37,45,46,85] .e) [2,18,38,42,48,85] (.n .e [2,18,38,44,46,85] .e)) [2,21,37,42,49,80] (.n (.n .e [2,21,37,43,48,80] .e) [2,21,37,44,47,80] (.n .e [2,21,37,45,46,80] .e))) [2,21,38,42,48,80] (.n (.n (.n (.n .e [2,21,38,42,49,79] .e) [2,21,38,43,48,79] .e) [2,21,38,44,46,80] (.n .e [2,21,38,44,47,79] .e)) [2,21,38,45,46,79] (.n (.n .e [2,22,37,42,49,79] .e) [2,22,37,43,48,79] (.n .e [2,22,37,44,47,79] .e)))) [2,22,37,45,46,79] (.n (.n (.n (.n (.n .e [2,22,38,42,48,79] .e) [2,22,38,44,46,79] .e) [2,25,37,42,49,74] (.n .e [2,25,37,43,48,74] .e)) [2,25,37,44,47,74] (.n (.n .e [2,25,37,45,46,74] .e) [2,25,38,42,48,74] (.n .e [2,25,38,42,49,73] .e))) [2,25,38,43,48,73] (.n (.n (.n (.n .e [2,25,38,44,46,74] .e) [2,25,38,44,47,73] .e) [2,25,38,45,46,73] (.n .e [2,26,37,42,49,73] .e)) [2,26,37,43,48,73] (.n (.n .e [2,26,37,44,47,73] .e) [2,26,37,45,46,73] (.n .e [2,26,38,42,48,73] .e))))) [2,26,38,44,46,73] (.n (.n (.n (.n (.n (.n .e [2,29,37,42,49,68] .e) [2,29,37,43,48,68] .e) [2,29,37,44,47,68] (.n .e [2,29,37,45,46,68] .e)) [2,29,38,42,48,68] (.n (.n .e [2,29,38,42,49,67] .e) [2,29,38,43,48,67] (.n .e [2,29,38,44,46,68] .e))) [2,29,38,44,47,67] (.n (.n (.n (.n .e [2,29,38,45,46,67] .e) [2,30,37,42,49,67] .e) [2,30,37,43,48,67] (.n .e [2,30,37,44,47,67] .e)) [2,30,37,45,46,67] (.n (.n .e [2,30,38,42,48,67] .e) [2,30,38,44,46,67] (.n .e [2,33,37,42,49,53] .e)))) [2,33,37,43,48,53] (.n (.n (.n (.n (.n .e [2,33,37,44,47,53] .e) [2,33,37,45,46,53] .e) [2,33,38,42,48,53] (.n .e [2,33,38,42,49,51] .e)) [2,33,38,43,48,51] (.n (.n .e [2,33,38,44,46,53] .e) [2,33,38,44,47,51] (.n .e [2,33,38,45,46,51] .e))) [2,34,37,42,49,51] (.n (.n (.n (.n .e [2,34,37,43,48,51] .e) [2,34,37,44,47,51] .e) [2,34,37,45,46,51] (.n .e [2,34,38,42,48,51] .e)) [2,34,38,44,46,51] (.n (.n .e [3,6,9,37,61,97] .e) [3,6,13,37,61,91] (.n .e [3,6,17,37,61,85] .e)))))) [3,6,21,37,61,79] (.n (.n (.n (.n (.n (.n (.n .e [3,6,25,37,61,73] .e) [3,6,29,37,61,67] .e) [3,6,33,37,51,61] (.n .e [3,6,37,42,46,103] .e)) [3,9,13,37,64,85] (.n (.n .e [3,9,21,37,64,73] .e) [3,9,29,37,51,64] (.n .e [3,9,37,42,48,97] .e))) [3,9,37,44,46,97] (.n (.n (.n (.n .e [3,13,21,37,64,67] .e) [3,13,25,37,51,64] .e) [3,13,37,42,48,91] (.n .e [3,13,37,44,46,91] .e)) [3,17,21,37,51,64] (.n (.n .e [3,17,37,42,48,85] .e) [3,17,37,44,46,85] (.n .e [3,21,37,42,48,79] .e)))) [3,21,37,44,46,79] (.n (.n (.n (.n (.n .e [3,25,37,42,48,73] .e) [3,25,37,44,46,73] .e) [3,29,37,42,48,67] (.n .e [3,29,37,44,46,67] .e)) [3,33,37,42,48,51] (.n (.n .e [3,33,37,44,46,51] .e) [4,6,9,37,63,97] (.n .e [4,6,10,37,61,97] .e))) [4,6,13,37,63,91] (.n (.n (.n (.n .e [4,6,14,37,61,91] .e) [4,6,17,37,63,85] .e) [4,6,18,37,61,85] (.n .e [4,6,21,37,63,79] .e)) [4,6,22,37,61,79] (.n (.n .e [4,6,25,37,63,73] .e) [4,6,26,37,61,73] (.n .e [4,6,29,37,63,67] .e))))) [4,6,30,37,61,67] (.n (.n (.n (.n (.n (.n .e [4,6,33,37,51,63] .e) [4,6,34,37,51,61] .e) [4,6,37,42,47,103] (.n .e [4,6,37,43,46,103] .e)) [4,8,9,37,61,97] (.n (.n .e [4,8,13,37,61,91] .e) [4,8,17,37,61,85] (.n .e [4,8,21,37,61,79] .e))) [4,8,25,37,61,73] (.n (.n (.n (.n .e [4,8,29,37,61,67] .e) [4,8,33,37,51,61] .e) [4,8,37,42,46,103] (.n .e [4,9,13,37,65,85] .e)) [4,9,14,37,64,85] (.n (.n .e [4,9,21,37,65,73] .e) [4,9,22,37,64,73] (.n .e [4,9,29,37,51,65] .e)))) [4,9,30,37,51,64] (.n (.n (.n (.n (.n .e [4,9,37,42,49,97] .e) [4,9,37,43,48,97] .e) [4,9,37,44,47,97] (.n .e [4,9,37,45,46,97] .e)) [4,10,13,37,64,85] (.n (.n .e [4,10,21,37,64,73] .e) [4,10,29,37,51,64] (.n .e [4,10,37,42,48,97] .e))) [4,10,37,44,46,97] (.n (.n (.n .e [4,13,21,37,65,67] .e) [4,13,22,37,64,67] (.n .e [4,13,25,37,51,65] .e)) [4,13,26,37,51,64] (.n (.n .e [4,13,37,42,49,91] .e) [4,13,37,43,48,91] (.n .e [4,13,37,44,47,91] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_12 : T5_12.states.all P5 = true := by decide +kernel
def T5_10 : ST := .n T5_11 [2,18,37,43,48,85] T5_12
set_option maxHeartbeats 0 in
private theorem cT5_10 : T5_10.states.all P5 = true := by
  unfold T5_10; rw [all_n, cT5_11, cT5_12] <;> decide +kernel
def T5_14 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [4,14,21,37,64,67] .e) [4,14,25,37,51,64] .e) [4,14,37,42,48,91] (.n .e [4,14,37,44,46,91] .e)) [4,17,21,37,51,65] (.n (.n .e [4,17,22,37,51,64] .e) [4,17,37,42,49,85] (.n .e [4,17,37,43,48,85] .e))) [4,17,37,44,47,85] (.n (.n (.n (.n .e [4,17,37,45,46,85] .e) [4,18,21,37,51,64] .e) [4,18,37,42,48,85] (.n .e [4,18,37,44,46,85] .e)) [4,21,37,42,49,79] (.n (.n .e [4,21,37,43,48,79] .e) [4,21,37,44,47,79] (.n .e [4,21,37,45,46,79] .e)))) [4,22,37,42,48,79] (.n (.n (.n (.n (.n .e [4,22,37,44,46,79] .e) [4,25,37,42,49,73] .e) [4,25,37,43,48,73] (.n .e [4,25,37,44,47,73] .e)) [4,25,37,45,46,73] (.n (.n .e [4,26,37,42,48,73] .e) [4,26,37,44,46,73] (.n .e [4,29,37,42,49,67] .e))) [4,29,37,43,48,67] (.n (.n (.n (.n .e [4,29,37,44,47,67] .e) [4,29,37,45,46,67] .e) [4,30,37,42,48,67] (.n .e [4,30,37,44,46,67] .e)) [4,33,37,42,49,51] (.n (.n .e [4,33,37,43,48,51] .e) [4,33,37,44,47,51] (.n .e [4,33,37,45,46,51] .e))))) [4,34,37,42,48,51] (.n (.n (.n (.n (.n (.n .e [4,34,37,44,46,51] .e) [6,9,13,21,40,62] .e) [6,9,29,37,59,63] (.n .e [6,9,29,38,57,63] .e)) [6,9,29,40,52,61] (.n (.n .e [6,9,29,40,53,63] .e) [6,9,29,41,51,63] (.n .e [6,9,30,37,57,63] .e))) [6,9,30,38,57,61] (.n (.n (.n (.n .e [6,9,30,40,51,63] .e) [6,9,30,41,51,61] .e) [6,10,29,37,57,63] (.n .e [6,10,29,38,57,61] .e)) [6,10,29,40,51,63] (.n (.n .e [6,10,29,41,51,61] .e) [6,10,30,37,57,61] (.n .e [6,10,30,40,51,61] .e)))) [6,13,25,37,59,63] (.n (.n (.n (.n (.n .e [6,13,25,38,57,63] .e) [6,13,25,40,52,61] .e) [6,13,25,40,53,63] (.n .e [6,13,25,41,51,63] .e)) [6,13,26,37,57,63] (.n (.n .e [6,13,26,38,57,61] .e) [6,13,26,40,51,63] (.n .e [6,13,26,41,51,61] .e))) [6,14,25,37,57,63] (.n (.n (.n (.n .e [6,14,25,38,57,61] .e) [6,14,25,40,51,63] .e) [6,14,25,41,51,61] (.n .e [6,14,26,37,57,61] .e)) [6,14,26,40,51,61] (.n (.n .e [6,17,21,37,59,63] .e) [6,17,21,38,57,63] (.n .e [6,17,21,40,52,61] .e)))))) [6,17,21,40,53,63] (.n (.n (.n (.n (.n (.n (.n .e [6,17,21,41,51,63] .e) [6,17,22,37,57,63] .e) [6,17,22,38,57,61] (.n .e [6,17,22,40,51,63] .e)) [6,17,22,41,51,61] (.n (.n .e [6,18,21,37,57,63] .e) [6,18,21,38,57,61] (.n .e [6,18,21,40,51,63] .e))) [6,18,21,41,51,61] (.n (.n (.n (.n .e [6,18,22,37,57,61] .e) [6,18,22,40,51,61] .e) [6,33,37,42,47,59] (.n .e [6,33,37,43,46,59] .e)) [6,33,37,43,47,57] (.n (.n .e [6,33,38,42,47,57] .e) [6,33,38,43,46,57] (.n .e [6,33,40,42,47,53] .e)))) [6,33,40,43,46,53] (.n (.n (.n (.n (.n .e [6,33,40,43,47,51] .e) [6,33,41,42,47,51] .e) [6,33,41,43,46,51] (.n .e [6,34,37,42,47,57] .e)) [6,34,37,43,46,57] (.n (.n .e [6,34,38,42,46,57] .e) [6,34,40,42,47,51] (.n .e [6,34,40,43,46,51] .e))) [6,34,41,42,46,51] (.n (.n (.n (.n .e [7,33,37,42,46,51] .e) [8,9,29,37,59,61] .e) [8,9,29,38,57,61] (.n .e [8,9,29,40,53,61] .e)) [8,9,29,41,51,61] (.n (.n .e [8,9,30,37,57,61] .e) [8,9,30,40,51,61] (.n .e [8,10,29,37,57,61] .e))))) [8,10,29,40,51,61] (.n (.n (.n (.n (.n (.n .e [8,13,25,37,59,61] .e) [8,13,25,38,57,61] .e) [8,13,25,40,53,61] (.n .e [8,13,25,41,51,61] .e)) [8,13,26,37,57,61] (.n (.n .e [8,13,26,40,51,61] .e) [8,14,25,37,57,61] (.n .e [8,14,25,40,51,61] .e))) [8,17,21,37,59,61] (.n (.n (.n (.n .e [8,17,21,38,57,61] .e) [8,17,21,40,53,61] .e) [8,17,21,41,51,61] (.n .e [8,17,22,37,57,61] .e)) [8,17,22,40,51,61] (.n (.n .e [8,18,21,37,57,61] .e) [8,18,21,40,51,61] (.n .e [8,33,37,42,46,59] .e)))) [8,33,38,42,46,57] (.n (.n (.n (.n (.n .e [8,33,40,42,46,53] .e) [8,33,41,42,46,51] .e) [8,34,37,42,46,57] (.n .e [8,34,40,42,46,51] .e)) [9,13,21,37,58,64] (.n (.n .e [9,13,21,37,59,65] .e) [9,13,21,38,57,65] (.n .e [9,13,21,40,52,64] .e))) [9,13,21,40,53,65] (.n (.n (.n (.n .e [9,13,21,41,51,65] .e) [9,13,22,37,57,65] .e) [9,13,22,38,57,64] (.n .e [9,13,22,40,51,65] .e)) [9,13,22,41,51,64] (.n (.n .e [9,14,21,37,57,65] .e) [9,14,21,38,57,64] (.n .e [9,14,21,40,51,65] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_14 : T5_14.states.all P5 = true := by decide +kernel
def T5_15 : ST := (.n (.n (.n (.n (.n (.n (.n (.n .e [9,14,22,37,57,64] .e) [9,14,22,40,51,64] .e) [9,29,37,42,49,59] (.n .e [9,29,37,43,48,59] .e)) [9,29,37,44,47,59] (.n (.n .e [9,29,37,45,46,59] .e) [9,29,38,42,49,57] (.n .e [9,29,38,43,48,57] .e))) [9,29,38,44,47,57] (.n (.n (.n (.n .e [9,29,38,45,46,57] .e) [9,29,40,42,49,53] .e) [9,29,40,43,48,53] (.n .e [9,29,40,44,47,53] .e)) [9,29,40,45,46,53] (.n (.n .e [9,29,41,42,49,51] .e) [9,29,41,43,48,51] (.n .e [9,29,41,44,47,51] .e)))) [9,29,41,45,46,51] (.n (.n (.n (.n (.n .e [9,30,37,42,49,57] .e) [9,30,37,43,48,57] .e) [9,30,37,44,47,57] (.n .e [9,30,37,45,46,57] .e)) [9,30,38,42,48,57] (.n (.n .e [9,30,38,44,46,57] .e) [9,30,40,42,49,51] (.n .e [9,30,40,43,48,51] .e))) [9,30,40,44,47,51] (.n (.n (.n (.n .e [9,30,40,45,46,51] .e) [9,30,41,42,48,51] .e) [9,30,41,44,46,51] (.n .e [10,13,21,37,57,65] .e)) [10,13,21,38,57,64] (.n (.n .e [10,13,21,40,51,65] .e) [10,13,21,41,51,64] (.n .e [10,13,22,37,57,64] .e))))) [10,13,22,40,51,64] (.n (.n (.n (.n (.n (.n .e [10,14,21,37,57,64] .e) [10,14,21,40,51,64] .e) [10,29,37,42,49,57] (.n .e [10,29,37,43,48,57] .e)) [10,29,37,44,47,57] (.n (.n .e [10,29,37,45,46,57] .e) [10,29,38,42,48,57] (.n .e [10,29,38,44,46,57] .e))) [10,29,40,42,49,51] (.n (.n (.n (.n .e [10,29,40,43,48,51] .e) [10,29,40,44,47,51] .e) [10,29,40,45,46,51] (.n .e [10,29,41,42,48,51] .e)) [10,29,41,44,46,51] (.n (.n .e [10,30,37,42,48,57] .e) [10,30,37,44,46,57] (.n .e [10,30,40,42,48,51] .e)))) [10,30,40,44,46,51] (.n (.n (.n (.n (.n .e [13,25,37,42,49,59] .e) [13,25,37,43,48,59] .e) [13,25,37,44,47,59] (.n .e [13,25,37,45,46,59] .e)) [13,25,38,42,49,57] (.n (.n .e [13,25,38,43,48,57] .e) [13,25,38,44,47,57] (.n .e [13,25,38,45,46,57] .e))) [13,25,40,42,49,53] (.n (.n (.n (.n .e [13,25,40,43,48,53] .e) [13,25,40,44,47,53] .e) [13,25,40,45,46,53] (.n .e [13,25,41,42,49,51] .e)) [13,25,41,43,48,51] (.n (.n .e [13,25,41,44,47,51] .e) [13,25,41,45,46,51] (.n .e [13,26,37,42,49,57] .e)))))) [13,26,37,43,48,57] (.n (.n (.n (.n (.n (.n (.n .e [13,26,37,44,47,57] .e) [13,26,37,45,46,57] .e) [13,26,38,42,48,57] (.n .e [13,26,38,44,46,57] .e)) [13,26,40,42,49,51] (.n (.n .e [13,26,40,43,48,51] .e) [13,26,40,44,47,51] (.n .e [13,26,40,45,46,51] .e))) [13,26,41,42,48,51] (.n (.n (.n (.n .e [13,26,41,44,46,51] .e) [14,25,37,42,49,57] .e) [14,25,37,43,48,57] (.n .e [14,25,37,44,47,57] .e)) [14,25,37,45,46,57] (.n (.n .e [14,25,38,42,48,57] .e) [14,25,38,44,46,57] (.n .e [14,25,40,42,49,51] .e)))) [14,25,40,43,48,51] (.n (.n (.n (.n (.n .e [14,25,40,44,47,51] .e) [14,25,40,45,46,51] .e) [14,25,41,42,48,51] (.n .e [14,25,41,44,46,51] .e)) [14,26,37,42,48,57] (.n (.n .e [14,26,37,44,46,57] .e) [14,26,40,42,48,51] (.n .e [14,26,40,44,46,51] .e))) [17,21,37,42,49,59] (.n (.n (.n (.n .e [17,21,37,43,48,59] .e) [17,21,37,44,47,59] .e) [17,21,37,45,46,59] (.n .e [17,21,38,42,49,57] .e)) [17,21,38,43,48,57] (.n (.n .e [17,21,38,44,47,57] .e) [17,21,38,45,46,57] (.n .e [17,21,40,42,49,53] .e))))) [17,21,40,43,48,53] (.n (.n (.n (.n (.n (.n .e [17,21,40,44,47,53] .e) [17,21,40,45,46,53] .e) [17,21,41,42,49,51] (.n .e [17,21,41,43,48,51] .e)) [17,21,41,44,47,51] (.n (.n .e [17,21,41,45,46,51] .e) [17,22,37,42,49,57] (.n .e [17,22,37,43,48,57] .e))) [17,22,37,44,47,57] (.n (.n (.n (.n .e [17,22,37,45,46,57] .e) [17,22,38,42,48,57] .e) [17,22,38,44,46,57] (.n .e [17,22,40,42,49,51] .e)) [17,22,40,43,48,51] (.n (.n .e [17,22,40,44,47,51] .e) [17,22,40,45,46,51] (.n .e [17,22,41,42,48,51] .e)))) [17,22,41,44,46,51] (.n (.n (.n (.n (.n .e [18,21,37,42,49,57] .e) [18,21,37,43,48,57] .e) [18,21,37,44,47,57] (.n .e [18,21,37,45,46,57] .e)) [18,21,38,42,48,57] (.n (.n .e [18,21,38,44,46,57] .e) [18,21,40,42,49,51] (.n .e [18,21,40,43,48,51] .e))) [18,21,40,44,47,51] (.n (.n (.n .e [18,21,40,45,46,51] .e) [18,21,41,42,48,51] (.n .e [18,21,41,44,46,51] .e)) [18,22,37,42,48,57] (.n (.n .e [18,22,37,44,46,57] .e) [18,22,40,42,48,51] (.n .e [18,22,40,44,46,51] .e)))))))
set_option maxHeartbeats 0 in
private theorem cT5_15 : T5_15.states.all P5 = true := by decide +kernel
def T5_13 : ST := .n T5_14 [9,14,21,41,51,64] T5_15
set_option maxHeartbeats 0 in
private theorem cT5_13 : T5_13.states.all P5 = true := by
  unfold T5_13; rw [all_n, cT5_14, cT5_15] <;> decide +kernel
def T5_9 : ST := .n T5_10 [4,13,37,45,46,91] T5_13
set_option maxHeartbeats 0 in
private theorem cT5_9 : T5_9.states.all P5 = true := by
  unfold T5_9; rw [all_n, cT5_10, cT5_13] <;> decide +kernel
def T5_1 : ST := .n T5_2 [2,6,21,37,63,80] T5_9
set_option maxHeartbeats 0 in
private theorem cT5_1 : T5_1.states.all P5 = true := by
  unfold T5_1; rw [all_n, cT5_2, cT5_9] <;> decide +kernel
def T5 : ST := T5_1
private theorem imp5 : ∀ c ∈ T5.states, Impossible 5 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 4) (o := O4) (ho_tab imp4) (List.all_eq_true.mp cT5_1 c hc)
-- budget 6: 1868 live sets
def O5 : List Sig → Bool := fun w => !known T5 w
def P6 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 5 0 (c.map dec) O5 O5)
def T6_6 : ST := (.n (.n (.n (.n (.n (.n .e [0,1,6,9,37,61,97] .e) [0,1,6,13,37,61,91] (.n .e [0,1,6,17,37,61,85] .e)) [0,1,6,21,37,61,79] (.n (.n .e [0,1,6,25,37,61,73] .e) [0,1,6,29,37,61,67] (.n .e [0,1,6,33,37,51,61] .e))) [0,1,6,37,42,46,103] (.n (.n (.n .e [0,1,9,13,37,64,85] .e) [0,1,9,21,37,64,73] (.n .e [0,1,9,29,37,51,64] .e)) [0,1,9,37,42,48,97] (.n (.n .e [0,1,9,37,44,46,97] .e) [0,1,13,21,37,64,67] .e))) [0,1,13,25,37,51,64] (.n (.n (.n (.n .e [0,1,13,37,42,48,91] .e) [0,1,13,37,44,46,91] (.n .e [0,1,17,21,37,51,64] .e)) [0,1,17,37,42,48,85] (.n (.n .e [0,1,17,37,44,46,85] .e) [0,1,21,37,42,48,79] (.n .e [0,1,21,37,44,46,79] .e))) [0,1,25,37,42,48,73] (.n (.n (.n .e [0,1,25,37,44,46,73] .e) [0,1,29,37,42,48,67] (.n .e [0,1,29,37,44,46,67] .e)) [0,1,33,37,42,48,51] (.n (.n .e [0,1,33,37,44,46,51] .e) [0,2,6,9,29,37,60] .e)))) [0,2,6,9,29,61,108] (.n (.n (.n (.n (.n .e [0,2,6,9,37,61,96] .e) [0,2,6,9,37,61,97] (.n .e [0,2,6,9,37,61,98] .e)) [0,2,6,9,37,61,103] (.n (.n .e [0,2,6,9,37,63,97] .e) [0,2,6,9,37,64,97] (.n .e [0,2,6,9,38,61,97] .e))) [0,2,6,10,37,61,97] (.n (.n (.n .e [0,2,6,13,25,37,60] .e) [0,2,6,13,25,61,108] (.n .e [0,2,6,13,37,61,90] .e)) [0,2,6,13,37,61,91] (.n (.n .e [0,2,6,13,37,61,92] .e) [0,2,6,13,37,61,103] .e))) [0,2,6,13,37,63,91] (.n (.n (.n (.n .e [0,2,6,13,37,64,91] .e) [0,2,6,13,38,61,91] (.n .e [0,2,6,14,37,61,91] .e)) [0,2,6,17,21,37,60] (.n (.n .e [0,2,6,17,21,61,108] .e) [0,2,6,17,37,61,84] .e)) [0,2,6,17,37,61,86] (.n (.n (.n .e [0,2,6,17,37,61,91] .e) [0,2,6,17,37,61,97] (.n .e [0,2,6,17,37,61,103] .e)) [0,2,6,17,37,63,85] (.n (.n .e [0,2,6,17,37,64,85] .e) [0,2,6,17,38,61,85] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_6 : T6_6.states.all P6 = true := by decide +kernel
def T6_7 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,21,37,61,78] .e) [0,2,6,21,37,61,79] (.n .e [0,2,6,21,37,61,80] .e)) [0,2,6,21,37,61,103] (.n (.n .e [0,2,6,21,37,63,79] .e) [0,2,6,21,37,64,79] (.n .e [0,2,6,21,38,61,79] .e))) [0,2,6,22,37,61,79] (.n (.n (.n .e [0,2,6,25,37,61,72] .e) [0,2,6,25,37,61,74] (.n .e [0,2,6,25,37,61,79] .e)) [0,2,6,25,37,61,97] (.n (.n .e [0,2,6,25,37,61,103] .e) [0,2,6,25,37,63,73] .e))) [0,2,6,25,37,64,73] (.n (.n (.n (.n .e [0,2,6,25,38,61,73] .e) [0,2,6,26,37,61,73] (.n .e [0,2,6,29,37,61,66] .e)) [0,2,6,29,37,61,68] (.n (.n .e [0,2,6,29,37,61,79] .e) [0,2,6,29,37,61,91] .e)) [0,2,6,29,37,61,103] (.n (.n (.n .e [0,2,6,29,37,63,67] .e) [0,2,6,29,37,64,67] (.n .e [0,2,6,29,38,61,67] .e)) [0,2,6,30,37,61,67] (.n (.n .e [0,2,6,33,37,50,61] .e) [0,2,6,33,37,51,61] .e)))) [0,2,6,33,37,51,63] (.n (.n (.n (.n (.n .e [0,2,6,33,37,51,64] .e) [0,2,6,33,37,53,61] (.n .e [0,2,6,33,37,57,61] .e)) [0,2,6,33,37,61,67] (.n (.n .e [0,2,6,33,37,61,73] .e) [0,2,6,33,37,61,79] (.n .e [0,2,6,33,37,61,85] .e))) [0,2,6,33,37,61,91] (.n (.n (.n .e [0,2,6,33,37,61,97] .e) [0,2,6,33,37,61,103] (.n .e [0,2,6,33,37,61,109] .e)) [0,2,6,33,38,51,61] (.n (.n .e [0,2,6,33,40,51,61] .e) [0,2,6,34,37,51,61] .e))) [0,2,6,37,42,46,103] (.n (.n (.n (.n .e [0,2,6,37,42,46,104] .e) [0,2,6,37,42,47,103] (.n .e [0,2,6,37,42,48,103] .e)) [0,2,6,37,42,61,103] (.n (.n .e [0,2,6,37,43,46,103] .e) [0,2,6,37,44,46,103] .e)) [0,2,6,37,46,61,103] (.n (.n (.n .e [0,2,6,37,51,61,103] .e) [0,2,6,37,61,67,97] (.n .e [0,2,6,37,61,67,103] .e)) [0,2,6,37,61,73,91] (.n (.n .e [0,2,6,37,61,73,103] .e) [0,2,6,37,61,79,85] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_7 : T6_7.states.all P6 = true := by decide +kernel
def T6_5 : ST := .n T6_6 [0,2,6,18,37,61,85] T6_7
set_option maxHeartbeats 0 in
private theorem cT6_5 : T6_5.states.all P6 = true := by
  unfold T6_5; rw [all_n, cT6_6, cT6_7] <;> decide +kernel
def T6_9 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,37,61,79,97] .e) [0,2,6,37,61,79,103] (.n .e [0,2,6,37,61,85,103] .e)) [0,2,6,37,61,91,97] (.n (.n .e [0,2,6,37,61,91,103] .e) [0,2,6,37,61,97,103] (.n .e [0,2,6,37,61,103] .e))) [0,2,6,38,42,46,103] (.n (.n (.n .e [0,2,8,9,37,61,97] .e) [0,2,8,13,37,61,91] (.n .e [0,2,8,17,37,61,85] .e)) [0,2,8,21,37,61,79] (.n (.n .e [0,2,8,25,37,61,73] .e) [0,2,8,29,37,61,67] .e))) [0,2,8,33,37,51,61] (.n (.n (.n (.n .e [0,2,8,37,42,46,103] .e) [0,2,9,13,21,64,108] (.n .e [0,2,9,13,37,64,84] .e)) [0,2,9,13,37,64,85] (.n (.n .e [0,2,9,13,37,64,86] .e) [0,2,9,13,37,64,91] (.n .e [0,2,9,13,37,64,97] .e))) [0,2,9,13,37,65,85] (.n (.n (.n .e [0,2,9,13,38,64,85] .e) [0,2,9,14,37,64,85] (.n .e [0,2,9,17,37,64,85] .e)) [0,2,9,21,37,64,72] (.n (.n .e [0,2,9,21,37,64,73] .e) [0,2,9,21,37,64,74] .e)))) [0,2,9,21,37,64,79] (.n (.n (.n (.n (.n .e [0,2,9,21,37,64,97] .e) [0,2,9,21,37,65,73] (.n .e [0,2,9,21,38,64,73] .e)) [0,2,9,22,37,64,73] (.n (.n .e [0,2,9,25,37,64,73] .e) [0,2,9,29,37,50,64] (.n .e [0,2,9,29,37,51,64] .e))) [0,2,9,29,37,51,65] (.n (.n (.n .e [0,2,9,29,37,53,64] .e) [0,2,9,29,37,57,64] (.n .e [0,2,9,29,37,64,67] .e)) [0,2,9,29,37,64,73] (.n (.n .e [0,2,9,29,37,64,85] .e) [0,2,9,29,37,64,97] .e))) [0,2,9,29,37,64,109] (.n (.n (.n (.n .e [0,2,9,29,38,51,64] .e) [0,2,9,29,40,51,64] (.n .e [0,2,9,30,37,51,64] .e)) [0,2,9,33,37,51,64] (.n (.n .e [0,2,9,37,42,48,97] .e) [0,2,9,37,42,48,98] .e)) [0,2,9,37,42,48,103] (.n (.n (.n .e [0,2,9,37,42,49,97] .e) [0,2,9,37,42,64,97] (.n .e [0,2,9,37,43,48,97] .e)) [0,2,9,37,44,46,97] (.n (.n .e [0,2,9,37,44,46,98] .e) [0,2,9,37,44,46,103] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_9 : T6_9.states.all P6 = true := by decide +kernel
def T6_10 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,9,37,44,48,97] .e) [0,2,9,37,44,61,97] (.n .e [0,2,9,37,44,64,97] .e)) [0,2,9,37,45,46,97] (.n (.n .e [0,2,9,37,46,64,97] .e) [0,2,9,37,48,61,97] (.n .e [0,2,9,37,48,64,97] .e))) [0,2,9,37,51,64,97] (.n (.n (.n .e [0,2,9,37,61,64,97] .e) [0,2,9,37,64,73,85] (.n .e [0,2,9,37,64,73,97] .e)) [0,2,9,37,64,85,97] (.n (.n .e [0,2,9,37,64,97] .e) [0,2,9,38,42,48,97] .e))) [0,2,9,38,44,46,97] (.n (.n (.n (.n .e [0,2,10,13,37,64,85] .e) [0,2,10,21,37,64,73] (.n .e [0,2,10,29,37,51,64] .e)) [0,2,10,37,42,48,97] (.n (.n .e [0,2,10,37,44,46,97] .e) [0,2,13,17,37,64,85] .e)) [0,2,13,21,37,64,66] (.n (.n (.n .e [0,2,13,21,37,64,67] .e) [0,2,13,21,37,64,68] (.n .e [0,2,13,21,37,64,79] .e)) [0,2,13,21,37,64,91] (.n (.n .e [0,2,13,21,37,65,67] .e) [0,2,13,21,38,64,67] .e)))) [0,2,13,22,37,64,67] (.n (.n (.n (.n (.n .e [0,2,13,25,37,50,64] .e) [0,2,13,25,37,51,64] (.n .e [0,2,13,25,37,51,65] .e)) [0,2,13,25,37,53,64] (.n (.n .e [0,2,13,25,37,57,64] .e) [0,2,13,25,37,64,67] (.n .e [0,2,13,25,37,64,73] .e))) [0,2,13,25,37,64,85] (.n (.n (.n .e [0,2,13,25,37,64,91] .e) [0,2,13,25,37,64,109] (.n .e [0,2,13,25,38,51,64] .e)) [0,2,13,25,40,51,64] (.n (.n .e [0,2,13,26,37,51,64] .e) [0,2,13,29,37,64,67] .e))) [0,2,13,33,37,51,64] (.n (.n (.n (.n .e [0,2,13,37,42,48,91] .e) [0,2,13,37,42,48,92] (.n .e [0,2,13,37,42,48,103] .e)) [0,2,13,37,42,49,91] (.n (.n .e [0,2,13,37,42,64,91] .e) [0,2,13,37,43,48,91] .e)) [0,2,13,37,44,46,91] (.n (.n (.n .e [0,2,13,37,44,46,92] .e) [0,2,13,37,44,46,103] (.n .e [0,2,13,37,44,47,91] .e)) [0,2,13,37,44,48,91] (.n (.n .e [0,2,13,37,44,61,91] .e) [0,2,13,37,44,64,91] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_10 : T6_10.states.all P6 = true := by decide +kernel
def T6_8 : ST := .n T6_9 [0,2,9,37,44,47,97] T6_10
set_option maxHeartbeats 0 in
private theorem cT6_8 : T6_8.states.all P6 = true := by
  unfold T6_8; rw [all_n, cT6_9, cT6_10] <;> decide +kernel
def T6_4 : ST := .n T6_5 [0,2,6,37,61,79,91] T6_8
set_option maxHeartbeats 0 in
private theorem cT6_4 : T6_4.states.all P6 = true := by
  unfold T6_4; rw [all_n, cT6_5, cT6_8] <;> decide +kernel
def T6_12 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,2,13,37,46,64,91] .e) [0,2,13,37,48,61,91] (.n .e [0,2,13,37,48,64,91] .e)) [0,2,13,37,51,64,91] (.n (.n .e [0,2,13,37,61,64,91] .e) [0,2,13,37,64,67,85] (.n .e [0,2,13,37,64,67,91] .e))) [0,2,13,37,64,85,91] (.n (.n (.n .e [0,2,13,37,64,91] .e) [0,2,13,38,42,48,91] (.n .e [0,2,13,38,44,46,91] .e)) [0,2,14,21,37,64,67] (.n (.n .e [0,2,14,25,37,51,64] .e) [0,2,14,37,42,48,91] .e))) [0,2,14,37,44,46,91] (.n (.n (.n (.n .e [0,2,17,21,37,50,64] .e) [0,2,17,21,37,51,64] (.n .e [0,2,17,21,37,51,65] .e)) [0,2,17,21,37,53,64] (.n (.n .e [0,2,17,21,37,57,64] .e) [0,2,17,21,37,64,67] (.n .e [0,2,17,21,37,64,73] .e))) [0,2,17,21,37,64,79] (.n (.n (.n .e [0,2,17,21,37,64,85] .e) [0,2,17,21,37,64,109] (.n .e [0,2,17,21,38,51,64] .e)) [0,2,17,21,40,51,64] (.n (.n .e [0,2,17,22,37,51,64] .e) [0,2,17,25,37,51,64] .e)))) [0,2,17,29,37,51,64] (.n (.n (.n (.n (.n .e [0,2,17,33,37,51,64] .e) [0,2,17,37,42,48,86] (.n .e [0,2,17,37,42,48,91] .e)) [0,2,17,37,42,48,97] (.n (.n .e [0,2,17,37,42,48,103] .e) [0,2,17,37,42,49,85] (.n .e [0,2,17,37,42,64,85] .e))) [0,2,17,37,43,48,85] (.n (.n (.n .e [0,2,17,37,44,46,86] .e) [0,2,17,37,44,46,91] (.n .e [0,2,17,37,44,46,97] .e)) [0,2,17,37,44,46,103] (.n (.n .e [0,2,17,37,44,47,85] .e) [0,2,17,37,44,48,85] .e))) [0,2,17,37,44,61,85] (.n (.n (.n (.n .e [0,2,17,37,44,64,85] .e) [0,2,17,37,45,46,85] (.n .e [0,2,17,37,46,64,85] .e)) [0,2,17,37,48,61,85] (.n (.n .e [0,2,17,37,48,64,85] .e) [0,2,17,37,51,64,85] .e)) [0,2,17,37,61,64,85] (.n (.n (.n .e [0,2,17,37,64,85] .e) [0,2,17,38,42,48,85] (.n .e [0,2,17,38,44,46,85] .e)) [0,2,18,21,37,51,64] (.n (.n .e [0,2,18,37,42,48,85] .e) [0,2,18,37,44,46,85] .e))))) [0,2,21,25,37,64,73] (.n (.n (.n (.n (.n (.n .e [0,2,21,29,37,64,67] .e) [0,2,21,33,37,51,64] (.n .e [0,2,21,37,42,48,79] .e)) [0,2,21,37,42,48,80] (.n (.n .e [0,2,21,37,42,48,103] .e) [0,2,21,37,42,49,79] (.n .e [0,2,21,37,42,64,79] .e))) [0,2,21,37,43,48,79] (.n (.n (.n .e [0,2,21,37,44,46,79] .e) [0,2,21,37,44,46,80] (.n .e [0,2,21,37,44,46,103] .e)) [0,2,21,37,44,47,79] (.n (.n .e [0,2,21,37,44,48,79] .e) [0,2,21,37,44,61,79] .e))) [0,2,21,37,44,64,79] (.n (.n (.n (.n .e [0,2,21,37,45,46,79] .e) [0,2,21,37,46,64,79] (.n .e [0,2,21,37,48,61,79] .e)) [0,2,21,37,48,64,79] (.n (.n .e [0,2,21,37,51,64,79] .e) [0,2,21,37,61,64,79] .e)) [0,2,21,37,64,67,73] (.n (.n (.n .e [0,2,21,37,64,67,79] .e) [0,2,21,37,64,73,79] (.n .e [0,2,21,37,64,79] .e)) [0,2,21,38,42,48,79] (.n (.n .e [0,2,21,38,44,46,79] .e) [0,2,22,37,42,48,79] .e)))) [0,2,22,37,44,46,79] (.n (.n (.n (.n (.n .e [0,2,25,29,37,51,64] .e) [0,2,25,33,37,51,64] (.n .e [0,2,25,37,42,48,74] .e)) [0,2,25,37,42,48,79] (.n (.n .e [0,2,25,37,42,48,97] .e) [0,2,25,37,42,48,103] (.n .e [0,2,25,37,42,49,73] .e))) [0,2,25,37,42,64,73] (.n (.n (.n .e [0,2,25,37,43,48,73] .e) [0,2,25,37,44,46,74] (.n .e [0,2,25,37,44,46,79] .e)) [0,2,25,37,44,46,97] (.n (.n .e [0,2,25,37,44,46,103] .e) [0,2,25,37,44,47,73] .e))) [0,2,25,37,44,48,73] (.n (.n (.n (.n .e [0,2,25,37,44,61,73] .e) [0,2,25,37,44,64,73] (.n .e [0,2,25,37,45,46,73] .e)) [0,2,25,37,46,64,73] (.n (.n .e [0,2,25,37,48,61,73] .e) [0,2,25,37,48,64,73] .e)) [0,2,25,37,51,64,73] (.n (.n (.n .e [0,2,25,37,61,64,73] .e) [0,2,25,37,64,73] (.n .e [0,2,25,38,42,48,73] .e)) [0,2,25,38,44,46,73] (.n (.n .e [0,2,26,37,42,48,73] .e) [0,2,26,37,44,46,73] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_12 : T6_12.states.all P6 = true := by decide +kernel
def T6_13 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,2,29,37,42,48,68] .e) [0,2,29,37,42,48,79] (.n .e [0,2,29,37,42,48,91] .e)) [0,2,29,37,42,48,103] (.n (.n .e [0,2,29,37,42,49,67] .e) [0,2,29,37,42,64,67] (.n .e [0,2,29,37,43,48,67] .e))) [0,2,29,37,44,46,68] (.n (.n (.n .e [0,2,29,37,44,46,79] .e) [0,2,29,37,44,46,91] (.n .e [0,2,29,37,44,46,103] .e)) [0,2,29,37,44,47,67] (.n (.n .e [0,2,29,37,44,48,67] .e) [0,2,29,37,44,61,67] .e))) [0,2,29,37,44,64,67] (.n (.n (.n (.n .e [0,2,29,37,45,46,67] .e) [0,2,29,37,46,64,67] (.n .e [0,2,29,37,48,61,67] .e)) [0,2,29,37,48,64,67] (.n (.n .e [0,2,29,37,51,64,67] .e) [0,2,29,37,61,64,67] (.n .e [0,2,29,37,64,67] .e))) [0,2,29,38,42,48,67] (.n (.n (.n .e [0,2,29,38,44,46,67] .e) [0,2,30,37,42,48,67] (.n .e [0,2,30,37,44,46,67] .e)) [0,2,33,37,42,48,51] (.n (.n .e [0,2,33,37,42,48,53] .e) [0,2,33,37,42,48,57] .e)))) [0,2,33,37,42,48,67] (.n (.n (.n (.n (.n .e [0,2,33,37,42,48,73] .e) [0,2,33,37,42,48,79] (.n .e [0,2,33,37,42,48,85] .e)) [0,2,33,37,42,48,91] (.n (.n .e [0,2,33,37,42,48,97] .e) [0,2,33,37,42,48,103] (.n .e [0,2,33,37,42,48,109] .e))) [0,2,33,37,42,49,51] (.n (.n (.n .e [0,2,33,37,42,51,64] .e) [0,2,33,37,43,48,51] (.n .e [0,2,33,37,44,46,51] .e)) [0,2,33,37,44,46,53] (.n (.n .e [0,2,33,37,44,46,57] .e) [0,2,33,37,44,46,67] .e))) [0,2,33,37,44,46,73] (.n (.n (.n (.n .e [0,2,33,37,44,46,79] .e) [0,2,33,37,44,46,85] (.n .e [0,2,33,37,44,46,91] .e)) [0,2,33,37,44,46,97] (.n (.n .e [0,2,33,37,44,46,103] .e) [0,2,33,37,44,46,109] .e)) [0,2,33,37,44,47,51] (.n (.n (.n .e [0,2,33,37,44,48,51] .e) [0,2,33,37,44,51,61] (.n .e [0,2,33,37,44,51,64] .e)) [0,2,33,37,45,46,51] (.n (.n .e [0,2,33,37,46,51,64] .e) [0,2,33,37,48,51,61] .e))))) [0,2,33,37,48,51,64] (.n (.n (.n (.n (.n (.n .e [0,2,33,37,51,61,64] .e) [0,2,33,37,51,64] (.n .e [0,2,33,38,42,48,51] .e)) [0,2,33,38,44,46,51] (.n (.n .e [0,2,33,40,42,48,51] .e) [0,2,33,40,44,46,51] (.n .e [0,2,34,37,42,48,51] .e))) [0,2,34,37,44,46,51] (.n (.n (.n .e [0,2,37,42,44,46,103] .e) [0,2,37,42,46,48,103] (.n .e [0,2,37,42,48,51,103] .e)) [0,2,37,42,48,67,97] (.n (.n .e [0,2,37,42,48,67,103] .e) [0,2,37,42,48,73,91] .e))) [0,2,37,42,48,73,103] (.n (.n (.n (.n .e [0,2,37,42,48,79,85] .e) [0,2,37,42,48,79,91] (.n .e [0,2,37,42,48,79,97] .e)) [0,2,37,42,48,79,103] (.n (.n .e [0,2,37,42,48,85,103] .e) [0,2,37,42,48,91,97] .e)) [0,2,37,42,48,91,103] (.n (.n (.n .e [0,2,37,42,48,97,103] .e) [0,2,37,42,48,103] (.n .e [0,2,37,44,46,51,103] .e)) [0,2,37,44,46,67,97] (.n (.n .e [0,2,37,44,46,67,103] .e) [0,2,37,44,46,73,91] .e)))) [0,2,37,44,46,73,103] (.n (.n (.n (.n (.n .e [0,2,37,44,46,79,85] .e) [0,2,37,44,46,79,91] (.n .e [0,2,37,44,46,79,97] .e)) [0,2,37,44,46,79,103] (.n (.n .e [0,2,37,44,46,85,103] .e) [0,2,37,44,46,91,97] (.n .e [0,2,37,44,46,91,103] .e))) [0,2,37,44,46,97,103] (.n (.n (.n .e [0,2,37,44,46,103] .e) [0,4,6,9,37,61,97] (.n .e [0,4,6,13,37,61,91] .e)) [0,4,6,17,37,61,85] (.n (.n .e [0,4,6,21,37,61,79] .e) [0,4,6,25,37,61,73] .e))) [0,4,6,29,37,61,67] (.n (.n (.n (.n .e [0,4,6,33,37,51,61] .e) [0,4,6,37,42,46,103] (.n .e [0,4,9,13,37,64,85] .e)) [0,4,9,21,37,64,73] (.n (.n .e [0,4,9,29,37,51,64] .e) [0,4,9,37,42,48,97] .e)) [0,4,9,37,44,46,97] (.n (.n (.n .e [0,4,13,21,37,64,67] .e) [0,4,13,25,37,51,64] (.n .e [0,4,13,37,42,48,91] .e)) [0,4,13,37,44,46,91] (.n (.n .e [0,4,17,21,37,51,64] .e) [0,4,17,37,42,48,85] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_13 : T6_13.states.all P6 = true := by decide +kernel
def T6_11 : ST := .n T6_12 [0,2,29,33,37,51,64] T6_13
set_option maxHeartbeats 0 in
private theorem cT6_11 : T6_11.states.all P6 = true := by
  unfold T6_11; rw [all_n, cT6_12, cT6_13] <;> decide +kernel
def T6_3 : ST := .n T6_4 [0,2,13,37,45,46,91] T6_11
set_option maxHeartbeats 0 in
private theorem cT6_3 : T6_3.states.all P6 = true := by
  unfold T6_3; rw [all_n, cT6_4, cT6_11] <;> decide +kernel
def T6_16 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,4,21,37,42,48,79] .e) [0,4,21,37,44,46,79] (.n .e [0,4,25,37,42,48,73] .e)) [0,4,25,37,44,46,73] (.n (.n .e [0,4,29,37,42,48,67] .e) [0,4,29,37,44,46,67] (.n .e [0,4,33,37,42,48,51] .e))) [0,4,33,37,44,46,51] (.n (.n (.n .e [0,5,33,37,42,46,51] .e) [0,6,9,12,37,61,97] (.n .e [0,6,9,13,21,40,60] .e)) [0,6,9,13,21,61,111] (.n (.n .e [0,6,9,13,37,61,88] .e) [0,6,9,13,39,61,85] .e))) [0,6,9,13,40,61,84] (.n (.n (.n (.n .e [0,6,9,15,37,61,85] .e) [0,6,9,16,37,61,97] (.n .e [0,6,9,21,37,61,76] .e)) [0,6,9,21,39,61,73] (.n (.n .e [0,6,9,21,40,61,72] .e) [0,6,9,23,37,61,73] (.n .e [0,6,9,24,37,61,97] .e))) [0,6,9,29,37,55,61] (.n (.n (.n .e [0,6,9,29,37,56,61] .e) [0,6,9,29,37,57,63] (.n .e [0,6,9,29,37,57,64] .e)) [0,6,9,29,37,59,61] (.n (.n .e [0,6,9,29,37,61,71] .e) [0,6,9,29,37,61,77] .e)))) [0,6,9,29,37,61,89] (.n (.n (.n (.n (.n .e [0,6,9,29,37,61,101] .e) [0,6,9,29,37,61,112] (.n .e [0,6,9,29,38,57,61] .e)) [0,6,9,29,39,51,61] (.n (.n .e [0,6,9,29,40,50,61] .e) [0,6,9,29,40,51,63] (.n .e [0,6,9,29,40,51,64] .e))) [0,6,9,29,40,53,61] (.n (.n (.n .e [0,6,9,29,40,57,61] .e) [0,6,9,29,40,61,67] (.n .e [0,6,9,29,40,61,73] .e)) [0,6,9,29,40,61,85] (.n (.n .e [0,6,9,29,40,61,97] .e) [0,6,9,29,40,61,109] .e))) [0,6,9,29,40,61,112] (.n (.n (.n (.n .e [0,6,9,29,41,51,61] .e) [0,6,9,30,37,57,61] (.n .e [0,6,9,30,40,51,61] .e)) [0,6,9,31,37,51,61] (.n (.n .e [0,6,9,32,37,61,97] .e) [0,6,9,33,37,57,61] .e)) [0,6,9,33,40,51,61] (.n (.n (.n .e [0,6,9,37,40,61,97] .e) [0,6,9,37,42,46,100] (.n .e [0,6,9,37,57,61,97] .e)) [0,6,9,37,61,77,97] (.n (.n .e [0,6,9,37,61,89,97] .e) [0,6,9,37,61,97,101] .e))))) [0,6,9,39,42,46,97] (.n (.n (.n (.n (.n (.n .e [0,6,10,29,37,57,61] .e) [0,6,10,29,40,51,61] (.n .e [0,6,11,13,37,61,85] .e)) [0,6,11,21,37,61,73] (.n (.n .e [0,6,11,29,37,51,61] .e) [0,6,11,37,42,46,97] (.n .e [0,6,12,13,37,61,91] .e))) [0,6,12,17,37,61,85] (.n (.n (.n .e [0,6,12,21,37,61,79] .e) [0,6,12,25,37,61,73] (.n .e [0,6,12,29,37,61,67] .e)) [0,6,12,33,37,51,61] (.n (.n .e [0,6,12,37,42,46,103] .e) [0,6,13,16,37,61,91] .e))) [0,6,13,21,37,61,70] (.n (.n (.n (.n .e [0,6,13,21,39,61,67] .e) [0,6,13,21,40,61,66] (.n .e [0,6,13,23,37,61,67] .e)) [0,6,13,24,37,61,91] (.n (.n .e [0,6,13,25,37,55,61] .e) [0,6,13,25,37,56,61] .e)) [0,6,13,25,37,57,63] (.n (.n (.n .e [0,6,13,25,37,57,64] .e) [0,6,13,25,37,59,61] (.n .e [0,6,13,25,37,61,71] .e)) [0,6,13,25,37,61,77] (.n (.n .e [0,6,13,25,37,61,89] .e) [0,6,13,25,37,61,95] .e)))) [0,6,13,25,37,61,112] (.n (.n (.n (.n (.n .e [0,6,13,25,38,57,61] .e) [0,6,13,25,39,51,61] (.n .e [0,6,13,25,40,50,61] .e)) [0,6,13,25,40,51,63] (.n (.n .e [0,6,13,25,40,51,64] .e) [0,6,13,25,40,53,61] (.n .e [0,6,13,25,40,57,61] .e))) [0,6,13,25,40,61,67] (.n (.n (.n .e [0,6,13,25,40,61,73] .e) [0,6,13,25,40,61,85] (.n .e [0,6,13,25,40,61,91] .e)) [0,6,13,25,40,61,109] (.n (.n .e [0,6,13,25,40,61,112] .e) [0,6,13,25,41,51,61] .e))) [0,6,13,26,37,57,61] (.n (.n (.n (.n .e [0,6,13,26,40,51,61] .e) [0,6,13,27,37,51,61] (.n .e [0,6,13,28,37,61,91] .e)) [0,6,13,33,37,57,61] (.n (.n .e [0,6,13,33,40,51,61] .e) [0,6,13,37,40,61,91] .e)) [0,6,13,37,42,46,94] (.n (.n (.n .e [0,6,13,37,57,61,91] .e) [0,6,13,37,61,71,91] (.n .e [0,6,13,37,61,89,91] .e)) [0,6,13,37,61,91,95] (.n (.n .e [0,6,13,39,42,46,91] .e) [0,6,14,25,37,57,61] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_16 : T6_16.states.all P6 = true := by decide +kernel
def T6_17 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,6,15,21,37,61,67] .e) [0,6,15,25,37,51,61] (.n .e [0,6,15,37,42,46,91] .e)) [0,6,16,17,37,61,85] (.n (.n .e [0,6,16,21,37,61,79] .e) [0,6,16,25,37,61,73] (.n .e [0,6,16,29,37,61,67] .e))) [0,6,16,33,37,51,61] (.n (.n (.n .e [0,6,16,37,42,46,103] .e) [0,6,17,20,37,61,85] (.n .e [0,6,17,21,37,55,61] .e)) [0,6,17,21,37,56,61] (.n (.n .e [0,6,17,21,37,57,63] .e) [0,6,17,21,37,57,64] .e))) [0,6,17,21,37,59,61] (.n (.n (.n (.n .e [0,6,17,21,37,61,71] .e) [0,6,17,21,37,61,77] (.n .e [0,6,17,21,37,61,83] .e)) [0,6,17,21,37,61,89] (.n (.n .e [0,6,17,21,37,61,112] .e) [0,6,17,21,38,57,61] (.n .e [0,6,17,21,39,51,61] .e))) [0,6,17,21,40,50,61] (.n (.n (.n .e [0,6,17,21,40,51,63] .e) [0,6,17,21,40,51,64] (.n .e [0,6,17,21,40,53,61] .e)) [0,6,17,21,40,57,61] (.n (.n .e [0,6,17,21,40,61,67] .e) [0,6,17,21,40,61,73] .e)))) [0,6,17,21,40,61,79] (.n (.n (.n (.n (.n .e [0,6,17,21,40,61,85] .e) [0,6,17,21,40,61,109] (.n .e [0,6,17,21,40,61,112] .e)) [0,6,17,21,41,51,61] (.n (.n .e [0,6,17,22,37,57,61] .e) [0,6,17,22,40,51,61] (.n .e [0,6,17,23,37,51,61] .e))) [0,6,17,24,37,61,85] (.n (.n (.n .e [0,6,17,25,37,57,61] .e) [0,6,17,25,40,51,61] (.n .e [0,6,17,29,37,57,61] .e)) [0,6,17,29,40,51,61] (.n (.n .e [0,6,17,33,37,57,61] .e) [0,6,17,33,40,51,61] .e))) [0,6,17,37,40,61,85] (.n (.n (.n (.n .e [0,6,17,37,42,46,88] .e) [0,6,17,37,57,61,85] (.n .e [0,6,17,37,61,85,89] .e)) [0,6,17,39,42,46,85] (.n (.n .e [0,6,18,21,37,57,61] .e) [0,6,18,21,40,51,61] .e)) [0,6,19,21,37,51,61] (.n (.n (.n .e [0,6,19,37,42,46,85] .e) [0,6,20,21,37,61,79] (.n .e [0,6,20,33,37,51,61] .e)) [0,6,20,37,42,46,103] (.n (.n .e [0,6,21,24,37,61,79] .e) [0,6,21,33,37,57,61] .e))))) [0,6,21,33,40,51,61] (.n (.n (.n (.n (.n (.n .e [0,6,21,37,40,61,79] .e) [0,6,21,37,42,46,82] (.n .e [0,6,21,37,57,61,79] .e)) [0,6,21,37,61,71,79] (.n (.n .e [0,6,21,37,61,77,79] .e) [0,6,21,37,61,79,83] (.n .e [0,6,21,39,42,46,79] .e))) [0,6,23,37,42,46,79] (.n (.n (.n .e [0,6,24,25,37,61,73] .e) [0,6,24,29,37,61,67] (.n .e [0,6,24,33,37,51,61] .e)) [0,6,24,37,42,46,103] (.n (.n .e [0,6,25,28,37,61,73] .e) [0,6,25,29,37,57,61] .e))) [0,6,25,29,40,51,61] (.n (.n (.n (.n .e [0,6,25,33,37,57,61] .e) [0,6,25,33,40,51,61] (.n .e [0,6,25,37,40,61,73] .e)) [0,6,25,37,42,46,76] (.n (.n .e [0,6,25,37,57,61,73] .e) [0,6,25,37,61,73,77] .e)) [0,6,25,39,42,46,73] (.n (.n (.n .e [0,6,27,37,42,46,73] .e) [0,6,28,33,37,51,61] (.n .e [0,6,28,37,42,46,103] .e)) [0,6,29,32,37,61,67] (.n (.n .e [0,6,29,33,37,57,61] .e) [0,6,29,33,40,51,61] .e)))) [0,6,29,37,40,61,67] (.n (.n (.n (.n (.n .e [0,6,29,37,42,46,70] .e) [0,6,29,37,57,61,67] (.n .e [0,6,29,37,61,67,71] .e)) [0,6,29,39,42,46,67] (.n (.n .e [0,6,31,37,42,46,67] .e) [0,6,32,33,37,51,61] (.n .e [0,6,32,37,42,46,103] .e))) [0,6,33,36,37,51,61] (.n (.n (.n .e [0,6,33,37,40,51,61] .e) [0,6,33,37,42,46,55] (.n .e [0,6,33,37,42,46,57] .e)) [0,6,33,37,42,46,59] (.n (.n .e [0,6,33,37,42,46,71] .e) [0,6,33,37,42,46,77] .e))) [0,6,33,37,42,46,83] (.n (.n (.n (.n .e [0,6,33,37,42,46,89] .e) [0,6,33,37,42,46,95] (.n .e [0,6,33,37,42,46,101] .e)) [0,6,33,37,42,46,107] (.n (.n .e [0,6,33,37,42,46,112] .e) [0,6,33,37,42,47,57] .e)) [0,6,33,37,42,48,57] (.n (.n (.n .e [0,6,33,37,42,57,61] .e) [0,6,33,37,43,46,57] (.n .e [0,6,33,37,44,46,57] .e)) [0,6,33,37,46,57,61] (.n (.n .e [0,6,33,37,51,57,61] .e) [0,6,33,37,57,61] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_17 : T6_17.states.all P6 = true := by decide +kernel
def T6_15 : ST := .n T6_16 [0,6,14,25,40,51,61] T6_17
set_option maxHeartbeats 0 in
private theorem cT6_15 : T6_15.states.all P6 = true := by
  unfold T6_15; rw [all_n, cT6_16, cT6_17] <;> decide +kernel
def T6_19 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,6,33,39,42,46,51] .e) [0,6,33,40,42,46,51] (.n .e [0,6,33,40,42,46,53] .e)) [0,6,33,40,42,46,57] (.n (.n .e [0,6,33,40,42,46,67] .e) [0,6,33,40,42,46,73] (.n .e [0,6,33,40,42,46,79] .e))) [0,6,33,40,42,46,85] (.n (.n (.n .e [0,6,33,40,42,46,91] .e) [0,6,33,40,42,46,97] (.n .e [0,6,33,40,42,46,103] .e)) [0,6,33,40,42,46,109] (.n (.n .e [0,6,33,40,42,46,112] .e) [0,6,33,40,42,47,51] .e))) [0,6,33,40,42,48,51] (.n (.n (.n (.n .e [0,6,33,40,42,51,61] .e) [0,6,33,40,43,46,51] (.n .e [0,6,33,40,44,46,51] .e)) [0,6,33,40,46,51,61] (.n (.n .e [0,6,33,40,51,61] .e) [0,6,33,41,42,46,51] (.n .e [0,6,34,37,42,46,57] .e))) [0,6,34,40,42,46,51] (.n (.n (.n .e [0,6,35,37,42,46,51] .e) [0,6,36,37,42,46,103] (.n .e [0,6,37,40,42,46,103] .e)) [0,6,37,42,46,57,103] (.n (.n .e [0,6,37,42,46,71,103] .e) [0,6,37,42,46,77,103] .e)))) [0,6,37,42,46,83,103] (.n (.n (.n (.n (.n .e [0,6,37,42,46,89,103] .e) [0,6,37,42,46,95,103] (.n .e [0,6,37,42,46,101,103] .e)) [0,6,37,42,46,103,107] (.n (.n .e [0,8,9,29,37,57,61] .e) [0,8,9,29,40,51,61] (.n .e [0,8,13,25,37,57,61] .e))) [0,8,13,25,40,51,61] (.n (.n (.n .e [0,8,17,21,37,57,61] .e) [0,8,17,21,40,51,61] (.n .e [0,8,33,37,42,46,57] .e)) [0,8,33,40,42,46,51] (.n (.n .e [0,9,12,13,37,64,85] .e) [0,9,12,21,37,64,73] .e))) [0,9,12,29,37,51,64] (.n (.n (.n (.n .e [0,9,12,37,42,48,97] .e) [0,9,12,37,44,46,97] (.n .e [0,9,13,16,37,64,85] .e)) [0,9,13,21,37,54,64] (.n (.n .e [0,9,13,21,37,55,64] .e) [0,9,13,21,37,56,64] .e)) [0,9,13,21,37,57,64] (.n (.n (.n .e [0,9,13,21,37,57,65] .e) [0,9,13,21,37,59,64] (.n .e [0,9,13,21,37,64,71] .e)) [0,9,13,21,37,64,77] (.n (.n .e [0,9,13,21,37,64,89] .e) [0,9,13,21,37,64,112] .e))))) [0,9,13,21,38,57,64] (.n (.n (.n (.n (.n (.n .e [0,9,13,21,39,51,64] .e) [0,9,13,21,40,50,64] (.n .e [0,9,13,21,40,51,64] .e)) [0,9,13,21,40,51,65] (.n (.n .e [0,9,13,21,40,53,64] .e) [0,9,13,21,40,57,64] (.n .e [0,9,13,21,40,64,67] .e))) [0,9,13,21,40,64,73] (.n (.n (.n .e [0,9,13,21,40,64,85] .e) [0,9,13,21,40,64,109] (.n .e [0,9,13,21,40,64,112] .e)) [0,9,13,21,41,51,64] (.n (.n .e [0,9,13,22,37,57,64] .e) [0,9,13,22,40,51,64] .e))) [0,9,13,23,37,51,64] (.n (.n (.n (.n .e [0,9,13,24,37,64,85] .e) [0,9,13,25,37,57,64] (.n .e [0,9,13,25,40,51,64] .e)) [0,9,13,29,37,57,64] (.n (.n .e [0,9,13,29,40,51,64] .e) [0,9,13,37,40,64,85] .e)) [0,9,13,37,42,48,88] (.n (.n (.n .e [0,9,13,37,44,46,88] .e) [0,9,13,37,57,64,85] (.n .e [0,9,13,37,64,85,89] .e)) [0,9,13,39,42,48,85] (.n (.n .e [0,9,13,39,44,46,85] .e) [0,9,14,21,37,57,64] .e)))) [0,9,14,21,40,51,64] (.n (.n (.n (.n (.n .e [0,9,15,21,37,51,64] .e) [0,9,15,37,42,48,85] (.n .e [0,9,15,37,44,46,85] .e)) [0,9,16,21,37,64,73] (.n (.n .e [0,9,16,29,37,51,64] .e) [0,9,16,37,42,48,97] (.n .e [0,9,16,37,44,46,97] .e))) [0,9,17,21,37,57,64] (.n (.n (.n .e [0,9,17,21,40,51,64] .e) [0,9,21,24,37,64,73] (.n .e [0,9,21,29,37,57,64] .e)) [0,9,21,29,40,51,64] (.n (.n .e [0,9,21,37,40,64,73] .e) [0,9,21,37,42,48,76] .e))) [0,9,21,37,44,46,76] (.n (.n (.n (.n .e [0,9,21,37,57,64,73] .e) [0,9,21,37,64,73,77] (.n .e [0,9,21,39,42,48,73] .e)) [0,9,21,39,44,46,73] (.n (.n .e [0,9,23,37,42,48,73] .e) [0,9,23,37,44,46,73] .e)) [0,9,24,29,37,51,64] (.n (.n (.n .e [0,9,24,37,42,48,97] .e) [0,9,24,37,44,46,97] (.n .e [0,9,29,32,37,51,64] .e)) [0,9,29,37,40,51,64] (.n (.n .e [0,9,29,37,42,48,55] .e) [0,9,29,37,42,48,59] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_19 : T6_19.states.all P6 = true := by decide +kernel
def T6_20 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,9,29,37,42,48,77] .e) [0,9,29,37,42,48,89] (.n .e [0,9,29,37,42,48,101] .e)) [0,9,29,37,42,48,112] (.n (.n .e [0,9,29,37,42,49,57] .e) [0,9,29,37,42,57,64] (.n .e [0,9,29,37,43,48,57] .e))) [0,9,29,37,44,46,55] (.n (.n (.n .e [0,9,29,37,44,46,59] .e) [0,9,29,37,44,46,71] (.n .e [0,9,29,37,44,46,77] .e)) [0,9,29,37,44,46,89] (.n (.n .e [0,9,29,37,44,46,101] .e) [0,9,29,37,44,46,112] .e))) [0,9,29,37,44,47,57] (.n (.n (.n (.n .e [0,9,29,37,44,48,57] .e) [0,9,29,37,44,57,61] (.n .e [0,9,29,37,44,57,64] .e)) [0,9,29,37,45,46,57] (.n (.n .e [0,9,29,37,46,57,64] .e) [0,9,29,37,48,57,61] .e)) [0,9,29,37,48,57,64] (.n (.n (.n .e [0,9,29,37,51,57,64] .e) [0,9,29,37,57,61,64] (.n .e [0,9,29,37,57,64] .e)) [0,9,29,38,42,48,57] (.n (.n .e [0,9,29,38,44,46,57] .e) [0,9,29,39,42,48,51] .e)))) [0,9,29,39,44,46,51] (.n (.n (.n (.n (.n .e [0,9,29,40,42,48,53] .e) [0,9,29,40,42,48,57] (.n .e [0,9,29,40,42,48,67] .e)) [0,9,29,40,42,48,73] (.n (.n .e [0,9,29,40,42,48,85] .e) [0,9,29,40,42,48,97] (.n .e [0,9,29,40,42,48,109] .e))) [0,9,29,40,42,48,112] (.n (.n (.n .e [0,9,29,40,42,49,51] .e) [0,9,29,40,42,51,64] (.n .e [0,9,29,40,43,48,51] .e)) [0,9,29,40,44,46,53] (.n (.n .e [0,9,29,40,44,46,57] .e) [0,9,29,40,44,46,67] .e))) [0,9,29,40,44,46,73] (.n (.n (.n (.n .e [0,9,29,40,44,46,85] .e) [0,9,29,40,44,46,97] (.n .e [0,9,29,40,44,46,109] .e)) [0,9,29,40,44,46,112] (.n (.n .e [0,9,29,40,44,47,51] .e) [0,9,29,40,44,48,51] .e)) [0,9,29,40,44,51,61] (.n (.n (.n .e [0,9,29,40,44,51,64] .e) [0,9,29,40,45,46,51] (.n .e [0,9,29,40,46,51,64] .e)) [0,9,29,40,48,51,61] (.n (.n .e [0,9,29,40,48,51,64] .e) [0,9,29,40,51,61,64] .e))))) [0,9,29,40,51,64] (.n (.n (.n (.n (.n (.n .e [0,9,29,41,42,48,51] .e) [0,9,29,41,44,46,51] (.n .e [0,9,30,37,42,48,57] .e)) [0,9,30,37,44,46,57] (.n (.n .e [0,9,30,40,42,48,51] .e) [0,9,30,40,44,46,51] (.n .e [0,9,31,37,42,48,51] .e))) [0,9,31,37,44,46,51] (.n (.n (.n .e [0,9,32,37,42,48,97] .e) [0,9,32,37,44,46,97] (.n .e [0,9,33,37,42,48,57] .e)) [0,9,33,37,44,46,57] (.n (.n .e [0,9,33,40,42,48,51] .e) [0,9,33,40,44,46,51] .e))) [0,9,37,40,42,48,97] (.n (.n (.n (.n .e [0,9,37,40,44,46,97] .e) [0,9,37,42,48,57,97] (.n .e [0,9,37,42,48,77,97] .e)) [0,9,37,42,48,89,97] (.n (.n .e [0,9,37,42,48,97,101] .e) [0,9,37,44,46,57,97] .e)) [0,9,37,44,46,77,97] (.n (.n (.n .e [0,9,37,44,46,89,97] .e) [0,9,37,44,46,97,101] (.n .e [0,10,13,21,37,57,64] .e)) [0,10,13,21,40,51,64] (.n (.n .e [0,10,29,37,42,48,57] .e) [0,10,29,37,44,46,57] .e)))) [0,10,29,40,42,48,51] (.n (.n (.n (.n (.n .e [0,10,29,40,44,46,51] .e) [0,11,13,21,37,51,64] (.n .e [0,11,13,37,42,48,85] .e)) [0,11,13,37,44,46,85] (.n (.n .e [0,11,21,37,42,48,73] .e) [0,11,21,37,44,46,73] (.n .e [0,11,29,37,42,48,51] .e))) [0,11,29,37,44,46,51] (.n (.n (.n .e [0,12,13,21,37,64,67] .e) [0,12,13,25,37,51,64] (.n .e [0,12,13,37,42,48,91] .e)) [0,12,13,37,44,46,91] (.n (.n .e [0,12,17,21,37,51,64] .e) [0,12,17,37,42,48,85] .e))) [0,12,17,37,44,46,85] (.n (.n (.n (.n .e [0,12,21,37,42,48,79] .e) [0,12,21,37,44,46,79] (.n .e [0,12,25,37,42,48,73] .e)) [0,12,25,37,44,46,73] (.n (.n .e [0,12,29,37,42,48,67] .e) [0,12,29,37,44,46,67] .e)) [0,12,33,37,42,48,51] (.n (.n (.n .e [0,12,33,37,44,46,51] .e) [0,13,16,21,37,64,67] (.n .e [0,13,16,25,37,51,64] .e)) [0,13,16,37,42,48,91] (.n (.n .e [0,13,16,37,44,46,91] .e) [0,13,17,21,37,57,64] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_20 : T6_20.states.all P6 = true := by decide +kernel
def T6_18 : ST := .n T6_19 [0,9,29,37,42,48,71] T6_20
set_option maxHeartbeats 0 in
private theorem cT6_18 : T6_18.states.all P6 = true := by
  unfold T6_18; rw [all_n, cT6_19, cT6_20] <;> decide +kernel
def T6_14 : ST := .n T6_15 [0,6,33,38,42,46,57] T6_18
set_option maxHeartbeats 0 in
private theorem cT6_14 : T6_14.states.all P6 = true := by
  unfold T6_14; rw [all_n, cT6_15, cT6_18] <;> decide +kernel
def T6_2 : ST := .n T6_3 [0,4,17,37,44,46,85] T6_14
set_option maxHeartbeats 0 in
private theorem cT6_2 : T6_2.states.all P6 = true := by
  unfold T6_2; rw [all_n, cT6_3, cT6_14] <;> decide +kernel
def T6_24 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,13,21,24,37,64,67] .e) [0,13,21,25,37,57,64] (.n .e [0,13,21,25,40,51,64] .e)) [0,13,21,37,40,64,67] (.n (.n .e [0,13,21,37,42,48,70] .e) [0,13,21,37,44,46,70] (.n .e [0,13,21,37,57,64,67] .e))) [0,13,21,37,64,67,71] (.n (.n (.n .e [0,13,21,39,42,48,67] .e) [0,13,21,39,44,46,67] (.n .e [0,13,23,37,42,48,67] .e)) [0,13,23,37,44,46,67] (.n (.n .e [0,13,24,25,37,51,64] .e) [0,13,24,37,42,48,91] .e))) [0,13,24,37,44,46,91] (.n (.n (.n (.n .e [0,13,25,28,37,51,64] .e) [0,13,25,37,40,51,64] (.n .e [0,13,25,37,42,48,55] .e)) [0,13,25,37,42,48,59] (.n (.n .e [0,13,25,37,42,48,71] .e) [0,13,25,37,42,48,77] (.n .e [0,13,25,37,42,48,89] .e))) [0,13,25,37,42,48,95] (.n (.n (.n .e [0,13,25,37,42,48,112] .e) [0,13,25,37,42,49,57] (.n .e [0,13,25,37,42,57,64] .e)) [0,13,25,37,43,48,57] (.n (.n .e [0,13,25,37,44,46,55] .e) [0,13,25,37,44,46,59] .e)))) [0,13,25,37,44,46,71] (.n (.n (.n (.n (.n .e [0,13,25,37,44,46,77] .e) [0,13,25,37,44,46,89] (.n .e [0,13,25,37,44,46,95] .e)) [0,13,25,37,44,46,112] (.n (.n .e [0,13,25,37,44,47,57] .e) [0,13,25,37,44,48,57] (.n .e [0,13,25,37,44,57,61] .e))) [0,13,25,37,44,57,64] (.n (.n (.n .e [0,13,25,37,45,46,57] .e) [0,13,25,37,46,57,64] (.n .e [0,13,25,37,48,57,61] .e)) [0,13,25,37,48,57,64] (.n (.n .e [0,13,25,37,51,57,64] .e) [0,13,25,37,57,61,64] .e))) [0,13,25,37,57,64] (.n (.n (.n (.n .e [0,13,25,38,42,48,57] .e) [0,13,25,38,44,46,57] (.n .e [0,13,25,39,42,48,51] .e)) [0,13,25,39,44,46,51] (.n (.n .e [0,13,25,40,42,48,53] .e) [0,13,25,40,42,48,57] .e)) [0,13,25,40,42,48,67] (.n (.n (.n .e [0,13,25,40,42,48,73] .e) [0,13,25,40,42,48,85] (.n .e [0,13,25,40,42,48,91] .e)) [0,13,25,40,42,48,109] (.n (.n .e [0,13,25,40,42,48,112] .e) [0,13,25,40,42,49,51] .e))))) [0,13,25,40,42,51,64] (.n (.n (.n (.n (.n (.n .e [0,13,25,40,43,48,51] .e) [0,13,25,40,44,46,53] (.n .e [0,13,25,40,44,46,57] .e)) [0,13,25,40,44,46,67] (.n (.n .e [0,13,25,40,44,46,73] .e) [0,13,25,40,44,46,85] (.n .e [0,13,25,40,44,46,91] .e))) [0,13,25,40,44,46,109] (.n (.n (.n .e [0,13,25,40,44,46,112] .e) [0,13,25,40,44,47,51] (.n .e [0,13,25,40,44,48,51] .e)) [0,13,25,40,44,51,61] (.n (.n .e [0,13,25,40,44,51,64] .e) [0,13,25,40,45,46,51] .e))) [0,13,25,40,46,51,64] (.n (.n (.n (.n .e [0,13,25,40,48,51,61] .e) [0,13,25,40,48,51,64] (.n .e [0,13,25,40,51,61,64] .e)) [0,13,25,40,51,64] (.n (.n .e [0,13,25,41,42,48,51] .e) [0,13,25,41,44,46,51] .e)) [0,13,26,37,42,48,57] (.n (.n (.n .e [0,13,26,37,44,46,57] .e) [0,13,26,40,42,48,51] (.n .e [0,13,26,40,44,46,51] .e)) [0,13,27,37,42,48,51] (.n (.n .e [0,13,27,37,44,46,51] .e) [0,13,28,37,42,48,91] .e)))) [0,13,28,37,44,46,91] (.n (.n (.n (.n (.n .e [0,13,33,37,42,48,57] .e) [0,13,33,37,44,46,57] (.n .e [0,13,33,40,42,48,51] .e)) [0,13,33,40,44,46,51] (.n (.n .e [0,13,37,40,42,48,91] .e) [0,13,37,40,44,46,91] (.n .e [0,13,37,42,48,57,91] .e))) [0,13,37,42,48,71,91] (.n (.n (.n .e [0,13,37,42,48,89,91] .e) [0,13,37,42,48,91,95] (.n .e [0,13,37,44,46,57,91] .e)) [0,13,37,44,46,71,91] (.n (.n .e [0,13,37,44,46,89,91] .e) [0,13,37,44,46,91,95] .e))) [0,14,25,37,42,48,57] (.n (.n (.n (.n .e [0,14,25,37,44,46,57] .e) [0,14,25,40,42,48,51] (.n .e [0,14,25,40,44,46,51] .e)) [0,15,21,37,42,48,67] (.n (.n .e [0,15,21,37,44,46,67] .e) [0,15,25,37,42,48,51] .e)) [0,15,25,37,44,46,51] (.n (.n (.n .e [0,16,17,21,37,51,64] .e) [0,16,17,37,42,48,85] (.n .e [0,16,17,37,44,46,85] .e)) [0,16,21,37,42,48,79] (.n (.n .e [0,16,21,37,44,46,79] .e) [0,16,25,37,42,48,73] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_24 : T6_24.states.all P6 = true := by decide +kernel
def T6_25 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,16,29,37,42,48,67] .e) [0,16,29,37,44,46,67] (.n .e [0,16,33,37,42,48,51] .e)) [0,16,33,37,44,46,51] (.n (.n .e [0,17,20,21,37,51,64] .e) [0,17,20,37,42,48,85] (.n .e [0,17,20,37,44,46,85] .e))) [0,17,21,24,37,51,64] (.n (.n (.n .e [0,17,21,37,40,51,64] .e) [0,17,21,37,42,48,55] (.n .e [0,17,21,37,42,48,59] .e)) [0,17,21,37,42,48,71] (.n (.n .e [0,17,21,37,42,48,77] .e) [0,17,21,37,42,48,83] .e))) [0,17,21,37,42,48,89] (.n (.n (.n (.n .e [0,17,21,37,42,48,112] .e) [0,17,21,37,42,49,57] (.n .e [0,17,21,37,42,57,64] .e)) [0,17,21,37,43,48,57] (.n (.n .e [0,17,21,37,44,46,55] .e) [0,17,21,37,44,46,59] (.n .e [0,17,21,37,44,46,71] .e))) [0,17,21,37,44,46,77] (.n (.n (.n .e [0,17,21,37,44,46,83] .e) [0,17,21,37,44,46,89] (.n .e [0,17,21,37,44,46,112] .e)) [0,17,21,37,44,47,57] (.n (.n .e [0,17,21,37,44,48,57] .e) [0,17,21,37,44,57,61] .e)))) [0,17,21,37,44,57,64] (.n (.n (.n (.n (.n .e [0,17,21,37,45,46,57] .e) [0,17,21,37,46,57,64] (.n .e [0,17,21,37,48,57,61] .e)) [0,17,21,37,48,57,64] (.n (.n .e [0,17,21,37,51,57,64] .e) [0,17,21,37,57,61,64] (.n .e [0,17,21,37,57,64] .e))) [0,17,21,38,42,48,57] (.n (.n (.n .e [0,17,21,38,44,46,57] .e) [0,17,21,39,42,48,51] (.n .e [0,17,21,39,44,46,51] .e)) [0,17,21,40,42,48,53] (.n (.n .e [0,17,21,40,42,48,57] .e) [0,17,21,40,42,48,67] .e))) [0,17,21,40,42,48,73] (.n (.n (.n (.n .e [0,17,21,40,42,48,79] .e) [0,17,21,40,42,48,85] (.n .e [0,17,21,40,42,48,109] .e)) [0,17,21,40,42,48,112] (.n (.n .e [0,17,21,40,42,49,51] .e) [0,17,21,40,42,51,64] .e)) [0,17,21,40,43,48,51] (.n (.n (.n .e [0,17,21,40,44,46,53] .e) [0,17,21,40,44,46,57] (.n .e [0,17,21,40,44,46,67] .e)) [0,17,21,40,44,46,73] (.n (.n .e [0,17,21,40,44,46,79] .e) [0,17,21,40,44,46,85] .e))))) [0,17,21,40,44,46,109] (.n (.n (.n (.n (.n (.n .e [0,17,21,40,44,46,112] .e) [0,17,21,40,44,47,51] (.n .e [0,17,21,40,44,48,51] .e)) [0,17,21,40,44,51,61] (.n (.n .e [0,17,21,40,44,51,64] .e) [0,17,21,40,45,46,51] (.n .e [0,17,21,40,46,51,64] .e))) [0,17,21,40,48,51,61] (.n (.n (.n .e [0,17,21,40,48,51,64] .e) [0,17,21,40,51,61,64] (.n .e [0,17,21,40,51,64] .e)) [0,17,21,41,42,48,51] (.n (.n .e [0,17,21,41,44,46,51] .e) [0,17,22,37,42,48,57] .e))) [0,17,22,37,44,46,57] (.n (.n (.n (.n .e [0,17,22,40,42,48,51] .e) [0,17,22,40,44,46,51] (.n .e [0,17,23,37,42,48,51] .e)) [0,17,23,37,44,46,51] (.n (.n .e [0,17,24,37,42,48,85] .e) [0,17,24,37,44,46,85] .e)) [0,17,25,37,42,48,57] (.n (.n (.n .e [0,17,25,37,44,46,57] .e) [0,17,25,40,42,48,51] (.n .e [0,17,25,40,44,46,51] .e)) [0,17,29,37,42,48,57] (.n (.n .e [0,17,29,37,44,46,57] .e) [0,17,29,40,42,48,51] .e)))) [0,17,29,40,44,46,51] (.n (.n (.n (.n (.n .e [0,17,33,37,42,48,57] .e) [0,17,33,37,44,46,57] (.n .e [0,17,33,40,42,48,51] .e)) [0,17,33,40,44,46,51] (.n (.n .e [0,17,37,40,42,48,85] .e) [0,17,37,40,44,46,85] (.n .e [0,17,37,42,48,57,85] .e))) [0,17,37,42,48,85,89] (.n (.n (.n .e [0,17,37,44,46,57,85] .e) [0,17,37,44,46,85,89] (.n .e [0,18,21,37,42,48,57] .e)) [0,18,21,37,44,46,57] (.n (.n .e [0,18,21,40,42,48,51] .e) [0,18,21,40,44,46,51] .e))) [0,19,21,37,42,48,51] (.n (.n (.n (.n .e [0,19,21,37,44,46,51] .e) [0,20,21,37,42,48,79] (.n .e [0,20,21,37,44,46,79] .e)) [0,20,33,37,42,48,51] (.n (.n .e [0,20,33,37,44,46,51] .e) [0,21,24,37,42,48,79] .e)) [0,21,24,37,44,46,79] (.n (.n (.n .e [0,21,33,37,42,48,57] .e) [0,21,33,37,44,46,57] (.n .e [0,21,33,40,42,48,51] .e)) [0,21,33,40,44,46,51] (.n (.n .e [0,21,37,40,42,48,79] .e) [0,21,37,40,44,46,79] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_25 : T6_25.states.all P6 = true := by decide +kernel
def T6_23 : ST := .n T6_24 [0,16,25,37,44,46,73] T6_25
set_option maxHeartbeats 0 in
private theorem cT6_23 : T6_23.states.all P6 = true := by
  unfold T6_23; rw [all_n, cT6_24, cT6_25] <;> decide +kernel
def T6_27 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,21,37,42,48,71,79] .e) [0,21,37,42,48,77,79] (.n .e [0,21,37,42,48,79,83] .e)) [0,21,37,44,46,57,79] (.n (.n .e [0,21,37,44,46,71,79] .e) [0,21,37,44,46,77,79] (.n .e [0,21,37,44,46,79,83] .e))) [0,24,25,37,42,48,73] (.n (.n (.n .e [0,24,25,37,44,46,73] .e) [0,24,29,37,42,48,67] (.n .e [0,24,29,37,44,46,67] .e)) [0,24,33,37,42,48,51] (.n (.n .e [0,24,33,37,44,46,51] .e) [0,25,28,37,42,48,73] .e))) [0,25,28,37,44,46,73] (.n (.n (.n (.n .e [0,25,29,37,42,48,57] .e) [0,25,29,37,44,46,57] (.n .e [0,25,29,40,42,48,51] .e)) [0,25,29,40,44,46,51] (.n (.n .e [0,25,33,37,42,48,57] .e) [0,25,33,37,44,46,57] (.n .e [0,25,33,40,42,48,51] .e))) [0,25,33,40,44,46,51] (.n (.n (.n .e [0,25,37,40,42,48,73] .e) [0,25,37,40,44,46,73] (.n .e [0,25,37,42,48,57,73] .e)) [0,25,37,42,48,73,77] (.n (.n .e [0,25,37,44,46,57,73] .e) [0,25,37,44,46,73,77] .e)))) [0,28,33,37,42,48,51] (.n (.n (.n (.n (.n .e [0,28,33,37,44,46,51] .e) [0,29,32,37,42,48,67] (.n .e [0,29,32,37,44,46,67] .e)) [0,29,33,37,42,48,57] (.n (.n .e [0,29,33,37,44,46,57] .e) [0,29,33,40,42,48,51] (.n .e [0,29,33,40,44,46,51] .e))) [0,29,37,40,42,48,67] (.n (.n (.n .e [0,29,37,40,44,46,67] .e) [0,29,37,42,48,57,67] (.n .e [0,29,37,42,48,67,71] .e)) [0,29,37,44,46,57,67] (.n (.n .e [0,29,37,44,46,67,71] .e) [0,32,33,37,42,48,51] .e))) [0,32,33,37,44,46,51] (.n (.n (.n (.n .e [0,33,36,37,42,48,51] .e) [0,33,36,37,44,46,51] (.n .e [0,33,37,40,42,48,51] .e)) [0,33,37,40,44,46,51] (.n (.n .e [0,33,37,42,44,46,57] .e) [0,33,37,42,46,48,57] .e)) [0,33,37,42,48,51,57] (.n (.n (.n .e [0,33,37,42,48,57] .e) [0,33,37,44,46,51,57] (.n .e [0,33,37,44,46,57] .e)) [0,33,40,42,44,46,51] (.n (.n .e [0,33,40,42,46,48,51] .e) [0,33,40,42,48,51] .e))))) [0,33,40,44,46,51] (.n (.n (.n (.n (.n (.n .e [2,6,9,13,21,37,62] .e) [2,6,9,13,37,63,86] (.n .e [2,6,9,13,38,61,86] .e)) [2,6,9,13,38,63,85] (.n (.n .e [2,6,9,14,37,63,85] .e) [2,6,9,14,38,61,85] (.n .e [2,6,9,21,37,63,74] .e))) [2,6,9,21,38,61,74] (.n (.n (.n .e [2,6,9,21,38,63,73] .e) [2,6,9,22,37,63,73] (.n .e [2,6,9,22,38,61,73] .e)) [2,6,9,29,37,52,61] (.n (.n .e [2,6,9,29,37,53,63] .e) [2,6,9,29,38,51,63] .e))) [2,6,9,29,38,53,61] (.n (.n (.n (.n .e [2,6,9,30,37,51,63] .e) [2,6,9,30,38,51,61] (.n .e [2,6,9,37,42,47,98] .e)) [2,6,9,37,43,46,98] (.n (.n .e [2,6,9,37,43,47,97] .e) [2,6,9,38,42,46,98] .e)) [2,6,9,38,42,47,97] (.n (.n (.n .e [2,6,9,38,43,46,97] .e) [2,6,10,13,37,63,85] (.n .e [2,6,10,13,38,61,85] .e)) [2,6,10,14,37,61,85] (.n (.n .e [2,6,10,21,37,63,73] .e) [2,6,10,21,38,61,73] .e)))) [2,6,10,22,37,61,73] (.n (.n (.n (.n (.n .e [2,6,10,29,37,51,63] .e) [2,6,10,29,38,51,61] (.n .e [2,6,10,30,37,51,61] .e)) [2,6,10,37,42,47,97] (.n (.n .e [2,6,10,37,43,46,97] .e) [2,6,10,38,42,46,97] (.n .e [2,6,13,21,37,63,68] .e))) [2,6,13,21,38,61,68] (.n (.n (.n .e [2,6,13,21,38,63,67] .e) [2,6,13,22,37,63,67] (.n .e [2,6,13,22,38,61,67] .e)) [2,6,13,25,37,52,61] (.n (.n .e [2,6,13,25,37,53,63] .e) [2,6,13,25,38,51,63] .e))) [2,6,13,25,38,53,61] (.n (.n (.n (.n .e [2,6,13,26,37,51,63] .e) [2,6,13,26,38,51,61] (.n .e [2,6,13,37,42,47,92] .e)) [2,6,13,37,43,46,92] (.n (.n .e [2,6,13,37,43,47,91] .e) [2,6,13,38,42,46,92] .e)) [2,6,13,38,42,47,91] (.n (.n (.n .e [2,6,13,38,43,46,91] .e) [2,6,14,21,37,63,67] (.n .e [2,6,14,21,38,61,67] .e)) [2,6,14,22,37,61,67] (.n (.n .e [2,6,14,25,37,51,63] .e) [2,6,14,25,38,51,61] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_27 : T6_27.states.all P6 = true := by decide +kernel
def T6_29 : ST := (.n (.n (.n (.n (.n (.n .e [2,6,14,37,42,47,91] .e) [2,6,14,37,43,46,91] (.n .e [2,6,14,38,42,46,91] .e)) [2,6,17,21,37,52,61] (.n (.n .e [2,6,17,21,37,53,63] .e) [2,6,17,21,38,51,63] (.n .e [2,6,17,21,38,53,61] .e))) [2,6,17,22,37,51,63] (.n (.n (.n .e [2,6,17,22,38,51,61] .e) [2,6,17,37,42,47,86] (.n .e [2,6,17,37,43,46,86] .e)) [2,6,17,37,43,47,85] (.n (.n .e [2,6,17,38,42,46,86] .e) [2,6,17,38,42,47,85] .e))) [2,6,17,38,43,46,85] (.n (.n (.n (.n .e [2,6,18,21,37,51,63] .e) [2,6,18,21,38,51,61] (.n .e [2,6,18,22,37,51,61] .e)) [2,6,18,37,42,47,85] (.n (.n .e [2,6,18,37,43,46,85] .e) [2,6,18,38,42,46,85] .e)) [2,6,21,37,42,47,80] (.n (.n (.n .e [2,6,21,37,43,46,80] .e) [2,6,21,37,43,47,79] (.n .e [2,6,21,38,42,46,80] .e)) [2,6,21,38,42,47,79] (.n (.n .e [2,6,21,38,43,46,79] .e) [2,6,22,37,42,47,79] .e)))) [2,6,22,37,43,46,79] (.n (.n (.n (.n (.n .e [2,6,22,38,42,46,79] .e) [2,6,25,37,42,47,74] (.n .e [2,6,25,37,43,46,74] .e)) [2,6,25,37,43,47,73] (.n (.n .e [2,6,25,38,42,46,74] .e) [2,6,25,38,42,47,73] (.n .e [2,6,25,38,43,46,73] .e))) [2,6,26,37,42,47,73] (.n (.n (.n .e [2,6,26,37,43,46,73] .e) [2,6,26,38,42,46,73] (.n .e [2,6,29,37,42,47,68] .e)) [2,6,29,37,43,46,68] (.n (.n .e [2,6,29,37,43,47,67] .e) [2,6,29,38,42,46,68] .e))) [2,6,29,38,42,47,67] (.n (.n (.n (.n .e [2,6,29,38,43,46,67] .e) [2,6,30,37,42,47,67] (.n .e [2,6,30,37,43,46,67] .e)) [2,6,30,38,42,46,67] (.n (.n .e [2,6,33,37,42,47,53] .e) [2,6,33,37,43,46,53] .e)) [2,6,33,37,43,47,51] (.n (.n (.n .e [2,6,33,38,42,46,53] .e) [2,6,33,38,42,47,51] (.n .e [2,6,33,38,43,46,51] .e)) [2,6,34,37,42,47,51] (.n (.n .e [2,6,34,37,43,46,51] .e) [2,6,34,38,42,46,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_29 : T6_29.states.all P6 = true := by decide +kernel
def T6_30 : ST := (.n (.n (.n (.n (.n (.n .e [2,8,9,13,38,61,85] .e) [2,8,9,14,37,61,85] (.n .e [2,8,9,21,37,61,74] .e)) [2,8,9,21,38,61,73] (.n (.n .e [2,8,9,22,37,61,73] .e) [2,8,9,29,37,53,61] (.n .e [2,8,9,29,38,51,61] .e))) [2,8,9,30,37,51,61] (.n (.n (.n .e [2,8,9,37,42,46,98] .e) [2,8,9,38,42,46,97] (.n .e [2,8,10,13,37,61,85] .e)) [2,8,10,21,37,61,73] (.n (.n .e [2,8,10,29,37,51,61] .e) [2,8,10,37,42,46,97] .e))) [2,8,13,21,37,61,68] (.n (.n (.n (.n .e [2,8,13,21,38,61,67] .e) [2,8,13,22,37,61,67] (.n .e [2,8,13,25,37,53,61] .e)) [2,8,13,25,38,51,61] (.n (.n .e [2,8,13,26,37,51,61] .e) [2,8,13,37,42,46,92] .e)) [2,8,13,38,42,46,91] (.n (.n (.n .e [2,8,14,21,37,61,67] .e) [2,8,14,25,37,51,61] (.n .e [2,8,14,37,42,46,91] .e)) [2,8,17,21,37,53,61] (.n (.n .e [2,8,17,21,38,51,61] .e) [2,8,17,22,37,51,61] .e)))) [2,8,17,37,42,46,86] (.n (.n (.n (.n (.n .e [2,8,17,38,42,46,85] .e) [2,8,18,21,37,51,61] (.n .e [2,8,18,37,42,46,85] .e)) [2,8,21,37,42,46,80] (.n (.n .e [2,8,21,38,42,46,79] .e) [2,8,22,37,42,46,79] (.n .e [2,8,25,37,42,46,74] .e))) [2,8,25,38,42,46,73] (.n (.n (.n .e [2,8,26,37,42,46,73] .e) [2,8,29,37,42,46,68] (.n .e [2,8,29,38,42,46,67] .e)) [2,8,30,37,42,46,67] (.n (.n .e [2,8,33,37,42,46,53] .e) [2,8,33,38,42,46,51] .e))) [2,8,34,37,42,46,51] (.n (.n (.n (.n .e [2,9,13,21,37,52,64] .e) [2,9,13,21,37,53,65] (.n .e [2,9,13,21,38,51,65] .e)) [2,9,13,21,38,53,64] (.n (.n .e [2,9,13,22,37,51,65] .e) [2,9,13,22,38,51,64] .e)) [2,9,13,37,42,49,86] (.n (.n (.n .e [2,9,13,37,43,48,86] .e) [2,9,13,37,44,47,86] (.n .e [2,9,13,37,45,46,86] .e)) [2,9,13,38,42,48,86] (.n (.n .e [2,9,13,38,42,49,85] .e) [2,9,13,38,43,48,85] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_30 : T6_30.states.all P6 = true := by decide +kernel
def T6_28 : ST := .n T6_29 [2,8,9,13,37,61,86] T6_30
set_option maxHeartbeats 0 in
private theorem cT6_28 : T6_28.states.all P6 = true := by
  unfold T6_28; rw [all_n, cT6_29, cT6_30] <;> decide +kernel
def T6_26 : ST := .n T6_27 [2,6,14,26,37,51,61] T6_28
set_option maxHeartbeats 0 in
private theorem cT6_26 : T6_26.states.all P6 = true := by
  unfold T6_26; rw [all_n, cT6_27, cT6_28] <;> decide +kernel
def T6_22 : ST := .n T6_23 [0,21,37,42,48,57,79] T6_26
set_option maxHeartbeats 0 in
private theorem cT6_22 : T6_22.states.all P6 = true := by
  unfold T6_22; rw [all_n, cT6_23, cT6_26] <;> decide +kernel
def T6_34 : ST := (.n (.n (.n (.n (.n (.n .e [2,9,13,38,44,47,85] .e) [2,9,13,38,45,46,85] (.n .e [2,9,14,21,37,51,65] .e)) [2,9,14,21,38,51,64] (.n (.n .e [2,9,14,22,37,51,64] .e) [2,9,14,37,42,49,85] (.n .e [2,9,14,37,43,48,85] .e))) [2,9,14,37,44,47,85] (.n (.n (.n .e [2,9,14,37,45,46,85] .e) [2,9,14,38,42,48,85] (.n .e [2,9,14,38,44,46,85] .e)) [2,9,21,37,42,49,74] (.n (.n .e [2,9,21,37,43,48,74] .e) [2,9,21,37,44,47,74] .e))) [2,9,21,37,45,46,74] (.n (.n (.n (.n .e [2,9,21,38,42,48,74] .e) [2,9,21,38,42,49,73] (.n .e [2,9,21,38,43,48,73] .e)) [2,9,21,38,44,46,74] (.n (.n .e [2,9,21,38,44,47,73] .e) [2,9,21,38,45,46,73] (.n .e [2,9,22,37,42,49,73] .e))) [2,9,22,37,43,48,73] (.n (.n (.n .e [2,9,22,37,44,47,73] .e) [2,9,22,37,45,46,73] (.n .e [2,9,22,38,42,48,73] .e)) [2,9,22,38,44,46,73] (.n (.n .e [2,9,29,37,42,49,53] .e) [2,9,29,37,43,48,53] .e)))) [2,9,29,37,44,47,53] (.n (.n (.n (.n (.n .e [2,9,29,37,45,46,53] .e) [2,9,29,38,42,48,53] (.n .e [2,9,29,38,42,49,51] .e)) [2,9,29,38,43,48,51] (.n (.n .e [2,9,29,38,44,46,53] .e) [2,9,29,38,44,47,51] (.n .e [2,9,29,38,45,46,51] .e))) [2,9,30,37,42,49,51] (.n (.n (.n .e [2,9,30,37,43,48,51] .e) [2,9,30,37,44,47,51] (.n .e [2,9,30,37,45,46,51] .e)) [2,9,30,38,42,48,51] (.n (.n .e [2,9,30,38,44,46,51] .e) [2,10,13,21,37,51,65] .e))) [2,10,13,21,38,51,64] (.n (.n (.n (.n .e [2,10,13,22,37,51,64] .e) [2,10,13,37,42,49,85] (.n .e [2,10,13,37,43,48,85] .e)) [2,10,13,37,44,47,85] (.n (.n .e [2,10,13,37,45,46,85] .e) [2,10,13,38,42,48,85] .e)) [2,10,13,38,44,46,85] (.n (.n (.n .e [2,10,14,21,37,51,64] .e) [2,10,14,37,42,48,85] (.n .e [2,10,14,37,44,46,85] .e)) [2,10,21,37,42,49,73] (.n (.n .e [2,10,21,37,43,48,73] .e) [2,10,21,37,44,47,73] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_34 : T6_34.states.all P6 = true := by decide +kernel
def T6_35 : ST := (.n (.n (.n (.n (.n (.n .e [2,10,21,38,42,48,73] .e) [2,10,21,38,44,46,73] (.n .e [2,10,22,37,42,48,73] .e)) [2,10,22,37,44,46,73] (.n (.n .e [2,10,29,37,42,49,51] .e) [2,10,29,37,43,48,51] (.n .e [2,10,29,37,44,47,51] .e))) [2,10,29,37,45,46,51] (.n (.n (.n .e [2,10,29,38,42,48,51] .e) [2,10,29,38,44,46,51] (.n .e [2,10,30,37,42,48,51] .e)) [2,10,30,37,44,46,51] (.n (.n .e [2,13,21,37,42,49,68] .e) [2,13,21,37,43,48,68] .e))) [2,13,21,37,44,47,68] (.n (.n (.n (.n .e [2,13,21,37,45,46,68] .e) [2,13,21,38,42,48,68] (.n .e [2,13,21,38,42,49,67] .e)) [2,13,21,38,43,48,67] (.n (.n .e [2,13,21,38,44,46,68] .e) [2,13,21,38,44,47,67] .e)) [2,13,21,38,45,46,67] (.n (.n (.n .e [2,13,22,37,42,49,67] .e) [2,13,22,37,43,48,67] (.n .e [2,13,22,37,44,47,67] .e)) [2,13,22,37,45,46,67] (.n (.n .e [2,13,22,38,42,48,67] .e) [2,13,22,38,44,46,67] .e)))) [2,13,25,37,42,49,53] (.n (.n (.n (.n (.n .e [2,13,25,37,43,48,53] .e) [2,13,25,37,44,47,53] (.n .e [2,13,25,37,45,46,53] .e)) [2,13,25,38,42,48,53] (.n (.n .e [2,13,25,38,42,49,51] .e) [2,13,25,38,43,48,51] (.n .e [2,13,25,38,44,46,53] .e))) [2,13,25,38,44,47,51] (.n (.n (.n .e [2,13,25,38,45,46,51] .e) [2,13,26,37,42,49,51] (.n .e [2,13,26,37,43,48,51] .e)) [2,13,26,37,44,47,51] (.n (.n .e [2,13,26,37,45,46,51] .e) [2,13,26,38,42,48,51] .e))) [2,13,26,38,44,46,51] (.n (.n (.n (.n .e [2,14,21,37,42,49,67] .e) [2,14,21,37,43,48,67] (.n .e [2,14,21,37,44,47,67] .e)) [2,14,21,37,45,46,67] (.n (.n .e [2,14,21,38,42,48,67] .e) [2,14,21,38,44,46,67] .e)) [2,14,22,37,42,48,67] (.n (.n (.n .e [2,14,22,37,44,46,67] .e) [2,14,25,37,42,49,51] (.n .e [2,14,25,37,43,48,51] .e)) [2,14,25,37,44,47,51] (.n (.n .e [2,14,25,37,45,46,51] .e) [2,14,25,38,42,48,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_35 : T6_35.states.all P6 = true := by decide +kernel
def T6_33 : ST := .n T6_34 [2,10,21,37,45,46,73] T6_35
set_option maxHeartbeats 0 in
private theorem cT6_33 : T6_33.states.all P6 = true := by
  unfold T6_33; rw [all_n, cT6_34, cT6_35] <;> decide +kernel
def T6_37 : ST := (.n (.n (.n (.n (.n (.n .e [2,14,26,37,42,48,51] .e) [2,14,26,37,44,46,51] (.n .e [2,17,21,37,42,49,53] .e)) [2,17,21,37,43,48,53] (.n (.n .e [2,17,21,37,44,47,53] .e) [2,17,21,37,45,46,53] (.n .e [2,17,21,38,42,48,53] .e))) [2,17,21,38,42,49,51] (.n (.n (.n .e [2,17,21,38,43,48,51] .e) [2,17,21,38,44,46,53] (.n .e [2,17,21,38,44,47,51] .e)) [2,17,21,38,45,46,51] (.n (.n .e [2,17,22,37,42,49,51] .e) [2,17,22,37,43,48,51] .e))) [2,17,22,37,44,47,51] (.n (.n (.n (.n .e [2,17,22,37,45,46,51] .e) [2,17,22,38,42,48,51] (.n .e [2,17,22,38,44,46,51] .e)) [2,18,21,37,42,49,51] (.n (.n .e [2,18,21,37,43,48,51] .e) [2,18,21,37,44,47,51] (.n .e [2,18,21,37,45,46,51] .e))) [2,18,21,38,42,48,51] (.n (.n (.n .e [2,18,21,38,44,46,51] .e) [2,18,22,37,42,48,51] (.n .e [2,18,22,37,44,46,51] .e)) [3,6,9,13,37,61,85] (.n (.n .e [3,6,9,21,37,61,73] .e) [3,6,9,29,37,51,61] .e)))) [3,6,9,37,42,46,97] (.n (.n (.n (.n (.n .e [3,6,13,21,37,61,67] .e) [3,6,13,25,37,51,61] (.n .e [3,6,13,37,42,46,91] .e)) [3,6,17,21,37,51,61] (.n (.n .e [3,6,17,37,42,46,85] .e) [3,6,21,37,42,46,79] (.n .e [3,6,25,37,42,46,73] .e))) [3,6,29,37,42,46,67] (.n (.n (.n .e [3,6,33,37,42,46,51] .e) [3,9,13,21,37,51,64] (.n .e [3,9,13,37,42,48,85] .e)) [3,9,13,37,44,46,85] (.n (.n .e [3,9,21,37,42,48,73] .e) [3,9,21,37,44,46,73] .e))) [3,9,29,37,42,48,51] (.n (.n (.n (.n .e [3,9,29,37,44,46,51] .e) [3,13,21,37,42,48,67] (.n .e [3,13,21,37,44,46,67] .e)) [3,13,25,37,42,48,51] (.n (.n .e [3,13,25,37,44,46,51] .e) [3,17,21,37,42,48,51] .e)) [3,17,21,37,44,46,51] (.n (.n (.n .e [4,6,9,13,37,63,85] .e) [4,6,9,14,37,61,85] (.n .e [4,6,9,21,37,63,73] .e)) [4,6,9,22,37,61,73] (.n (.n .e [4,6,9,29,37,51,63] .e) [4,6,9,30,37,51,61] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_37 : T6_37.states.all P6 = true := by decide +kernel
def T6_38 : ST := (.n (.n (.n (.n (.n (.n .e [4,6,9,37,43,46,97] .e) [4,6,10,13,37,61,85] (.n .e [4,6,10,21,37,61,73] .e)) [4,6,10,29,37,51,61] (.n (.n .e [4,6,10,37,42,46,97] .e) [4,6,13,21,37,63,67] (.n .e [4,6,13,22,37,61,67] .e))) [4,6,13,25,37,51,63] (.n (.n (.n .e [4,6,13,26,37,51,61] .e) [4,6,13,37,42,47,91] (.n .e [4,6,13,37,43,46,91] .e)) [4,6,14,21,37,61,67] (.n (.n .e [4,6,14,25,37,51,61] .e) [4,6,14,37,42,46,91] .e))) [4,6,17,21,37,51,63] (.n (.n (.n (.n .e [4,6,17,22,37,51,61] .e) [4,6,17,37,42,47,85] (.n .e [4,6,17,37,43,46,85] .e)) [4,6,18,21,37,51,61] (.n (.n .e [4,6,18,37,42,46,85] .e) [4,6,21,37,42,47,79] .e)) [4,6,21,37,43,46,79] (.n (.n (.n .e [4,6,22,37,42,46,79] .e) [4,6,25,37,42,47,73] (.n .e [4,6,25,37,43,46,73] .e)) [4,6,26,37,42,46,73] (.n (.n .e [4,6,29,37,42,47,67] .e) [4,6,29,37,43,46,67] .e)))) [4,6,30,37,42,46,67] (.n (.n (.n (.n (.n .e [4,6,33,37,42,47,51] .e) [4,6,33,37,43,46,51] (.n .e [4,6,34,37,42,46,51] .e)) [4,8,9,13,37,61,85] (.n (.n .e [4,8,9,21,37,61,73] .e) [4,8,9,29,37,51,61] (.n .e [4,8,9,37,42,46,97] .e))) [4,8,13,21,37,61,67] (.n (.n (.n .e [4,8,13,25,37,51,61] .e) [4,8,13,37,42,46,91] (.n .e [4,8,17,21,37,51,61] .e)) [4,8,17,37,42,46,85] (.n (.n .e [4,8,21,37,42,46,79] .e) [4,8,25,37,42,46,73] .e))) [4,8,29,37,42,46,67] (.n (.n (.n (.n .e [4,8,33,37,42,46,51] .e) [4,9,13,21,37,51,65] (.n .e [4,9,13,22,37,51,64] .e)) [4,9,13,37,42,49,85] (.n (.n .e [4,9,13,37,43,48,85] .e) [4,9,13,37,44,47,85] .e)) [4,9,13,37,45,46,85] (.n (.n (.n .e [4,9,14,21,37,51,64] .e) [4,9,14,37,42,48,85] (.n .e [4,9,14,37,44,46,85] .e)) [4,9,21,37,42,49,73] (.n (.n .e [4,9,21,37,43,48,73] .e) [4,9,21,37,44,47,73] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_38 : T6_38.states.all P6 = true := by decide +kernel
def T6_36 : ST := .n T6_37 [4,6,9,37,42,47,97] T6_38
set_option maxHeartbeats 0 in
private theorem cT6_36 : T6_36.states.all P6 = true := by
  unfold T6_36; rw [all_n, cT6_37, cT6_38] <;> decide +kernel
def T6_32 : ST := .n T6_33 [2,14,25,38,44,46,51] T6_36
set_option maxHeartbeats 0 in
private theorem cT6_32 : T6_32.states.all P6 = true := by
  unfold T6_32; rw [all_n, cT6_33, cT6_36] <;> decide +kernel
def T6_40 : ST := (.n (.n (.n (.n (.n (.n (.n .e [4,9,22,37,42,48,73] .e) [4,9,22,37,44,46,73] (.n .e [4,9,29,37,42,49,51] .e)) [4,9,29,37,43,48,51] (.n (.n .e [4,9,29,37,44,47,51] .e) [4,9,29,37,45,46,51] (.n .e [4,9,30,37,42,48,51] .e))) [4,9,30,37,44,46,51] (.n (.n (.n .e [4,10,13,21,37,51,64] .e) [4,10,13,37,42,48,85] (.n .e [4,10,13,37,44,46,85] .e)) [4,10,21,37,42,48,73] (.n (.n .e [4,10,21,37,44,46,73] .e) [4,10,29,37,42,48,51] .e))) [4,10,29,37,44,46,51] (.n (.n (.n (.n .e [4,13,21,37,42,49,67] .e) [4,13,21,37,43,48,67] (.n .e [4,13,21,37,44,47,67] .e)) [4,13,21,37,45,46,67] (.n (.n .e [4,13,22,37,42,48,67] .e) [4,13,22,37,44,46,67] (.n .e [4,13,25,37,42,49,51] .e))) [4,13,25,37,43,48,51] (.n (.n (.n .e [4,13,25,37,44,47,51] .e) [4,13,25,37,45,46,51] (.n .e [4,13,26,37,42,48,51] .e)) [4,13,26,37,44,46,51] (.n (.n .e [4,14,21,37,42,48,67] .e) [4,14,21,37,44,46,67] .e)))) [4,14,25,37,42,48,51] (.n (.n (.n (.n (.n .e [4,14,25,37,44,46,51] .e) [4,17,21,37,42,49,51] (.n .e [4,17,21,37,43,48,51] .e)) [4,17,21,37,44,47,51] (.n (.n .e [4,17,21,37,45,46,51] .e) [4,17,22,37,42,48,51] (.n .e [4,17,22,37,44,46,51] .e))) [4,18,21,37,42,48,51] (.n (.n (.n .e [4,18,21,37,44,46,51] .e) [6,9,13,21,37,59,63] (.n .e [6,9,13,21,38,57,63] .e)) [6,9,13,21,40,52,61] (.n (.n .e [6,9,13,21,40,53,63] .e) [6,9,13,21,41,51,63] .e))) [6,9,13,22,37,57,63] (.n (.n (.n (.n .e [6,9,13,22,38,57,61] .e) [6,9,13,22,40,51,63] (.n .e [6,9,13,22,41,51,61] .e)) [6,9,14,21,37,57,63] (.n (.n .e [6,9,14,21,38,57,61] .e) [6,9,14,21,40,51,63] .e)) [6,9,14,21,41,51,61] (.n (.n (.n .e [6,9,14,22,37,57,61] .e) [6,9,14,22,40,51,61] (.n .e [6,9,29,37,42,47,59] .e)) [6,9,29,37,43,46,59] (.n (.n .e [6,9,29,37,43,47,57] .e) [6,9,29,38,42,47,57] .e))))) [6,9,29,38,43,46,57] (.n (.n (.n (.n (.n (.n .e [6,9,29,40,42,47,53] .e) [6,9,29,40,43,46,53] (.n .e [6,9,29,40,43,47,51] .e)) [6,9,29,41,42,47,51] (.n (.n .e [6,9,29,41,43,46,51] .e) [6,9,30,37,42,47,57] (.n .e [6,9,30,37,43,46,57] .e))) [6,9,30,38,42,46,57] (.n (.n (.n .e [6,9,30,40,42,47,51] .e) [6,9,30,40,43,46,51] (.n .e [6,9,30,41,42,46,51] .e)) [6,10,13,21,37,57,63] (.n (.n .e [6,10,13,21,38,57,61] .e) [6,10,13,21,40,51,63] .e))) [6,10,13,21,41,51,61] (.n (.n (.n (.n .e [6,10,13,22,37,57,61] .e) [6,10,13,22,40,51,61] (.n .e [6,10,14,21,37,57,61] .e)) [6,10,14,21,40,51,61] (.n (.n .e [6,10,29,37,42,47,57] .e) [6,10,29,37,43,46,57] .e)) [6,10,29,38,42,46,57] (.n (.n (.n .e [6,10,29,40,42,47,51] .e) [6,10,29,40,43,46,51] (.n .e [6,10,29,41,42,46,51] .e)) [6,10,30,37,42,46,57] (.n (.n .e [6,10,30,40,42,46,51] .e) [6,13,25,37,42,47,59] .e)))) [6,13,25,37,43,46,59] (.n (.n (.n (.n (.n .e [6,13,25,37,43,47,57] .e) [6,13,25,38,42,47,57] (.n .e [6,13,25,38,43,46,57] .e)) [6,13,25,40,42,47,53] (.n (.n .e [6,13,25,40,43,46,53] .e) [6,13,25,40,43,47,51] (.n .e [6,13,25,41,42,47,51] .e))) [6,13,25,41,43,46,51] (.n (.n (.n .e [6,13,26,37,42,47,57] .e) [6,13,26,37,43,46,57] (.n .e [6,13,26,38,42,46,57] .e)) [6,13,26,40,42,47,51] (.n (.n .e [6,13,26,40,43,46,51] .e) [6,13,26,41,42,46,51] .e))) [6,14,25,37,42,47,57] (.n (.n (.n (.n .e [6,14,25,37,43,46,57] .e) [6,14,25,38,42,46,57] (.n .e [6,14,25,40,42,47,51] .e)) [6,14,25,40,43,46,51] (.n (.n .e [6,14,25,41,42,46,51] .e) [6,14,26,37,42,46,57] .e)) [6,14,26,40,42,46,51] (.n (.n (.n .e [6,17,21,37,42,47,59] .e) [6,17,21,37,43,46,59] (.n .e [6,17,21,37,43,47,57] .e)) [6,17,21,38,42,47,57] (.n (.n .e [6,17,21,38,43,46,57] .e) [6,17,21,40,42,47,53] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_40 : T6_40.states.all P6 = true := by decide +kernel
def T6_41 : ST := (.n (.n (.n (.n (.n (.n (.n .e [6,17,21,40,43,47,51] .e) [6,17,21,41,42,47,51] (.n .e [6,17,21,41,43,46,51] .e)) [6,17,22,37,42,47,57] (.n (.n .e [6,17,22,37,43,46,57] .e) [6,17,22,38,42,46,57] (.n .e [6,17,22,40,42,47,51] .e))) [6,17,22,40,43,46,51] (.n (.n (.n .e [6,17,22,41,42,46,51] .e) [6,18,21,37,42,47,57] (.n .e [6,18,21,37,43,46,57] .e)) [6,18,21,38,42,46,57] (.n (.n .e [6,18,21,40,42,47,51] .e) [6,18,21,40,43,46,51] .e))) [6,18,21,41,42,46,51] (.n (.n (.n (.n .e [6,18,22,37,42,46,57] .e) [6,18,22,40,42,46,51] (.n .e [8,9,13,21,37,59,61] .e)) [8,9,13,21,38,57,61] (.n (.n .e [8,9,13,21,40,53,61] .e) [8,9,13,21,41,51,61] .e)) [8,9,13,22,37,57,61] (.n (.n (.n .e [8,9,13,22,40,51,61] .e) [8,9,14,21,37,57,61] (.n .e [8,9,14,21,40,51,61] .e)) [8,9,29,37,42,46,59] (.n (.n .e [8,9,29,38,42,46,57] .e) [8,9,29,40,42,46,53] .e)))) [8,9,29,41,42,46,51] (.n (.n (.n (.n (.n .e [8,9,30,37,42,46,57] .e) [8,9,30,40,42,46,51] (.n .e [8,10,13,21,37,57,61] .e)) [8,10,13,21,40,51,61] (.n (.n .e [8,10,29,37,42,46,57] .e) [8,10,29,40,42,46,51] (.n .e [8,13,25,37,42,46,59] .e))) [8,13,25,38,42,46,57] (.n (.n (.n .e [8,13,25,40,42,46,53] .e) [8,13,25,41,42,46,51] (.n .e [8,13,26,37,42,46,57] .e)) [8,13,26,40,42,46,51] (.n (.n .e [8,14,25,37,42,46,57] .e) [8,14,25,40,42,46,51] .e))) [8,17,21,37,42,46,59] (.n (.n (.n (.n .e [8,17,21,38,42,46,57] .e) [8,17,21,40,42,46,53] (.n .e [8,17,21,41,42,46,51] .e)) [8,17,22,37,42,46,57] (.n (.n .e [8,17,22,40,42,46,51] .e) [8,18,21,37,42,46,57] .e)) [8,18,21,40,42,46,51] (.n (.n (.n .e [9,13,21,37,42,49,59] .e) [9,13,21,37,43,48,59] (.n .e [9,13,21,37,44,47,59] .e)) [9,13,21,37,45,46,59] (.n (.n .e [9,13,21,38,42,49,57] .e) [9,13,21,38,43,48,57] .e))))) [9,13,21,38,44,47,57] (.n (.n (.n (.n (.n (.n .e [9,13,21,38,45,46,57] .e) [9,13,21,40,42,49,53] (.n .e [9,13,21,40,43,48,53] .e)) [9,13,21,40,44,47,53] (.n (.n .e [9,13,21,40,45,46,53] .e) [9,13,21,41,42,49,51] (.n .e [9,13,21,41,43,48,51] .e))) [9,13,21,41,44,47,51] (.n (.n (.n .e [9,13,21,41,45,46,51] .e) [9,13,22,37,42,49,57] (.n .e [9,13,22,37,43,48,57] .e)) [9,13,22,37,44,47,57] (.n (.n .e [9,13,22,37,45,46,57] .e) [9,13,22,38,42,48,57] .e))) [9,13,22,38,44,46,57] (.n (.n (.n (.n .e [9,13,22,40,42,49,51] .e) [9,13,22,40,43,48,51] (.n .e [9,13,22,40,44,47,51] .e)) [9,13,22,40,45,46,51] (.n (.n .e [9,13,22,41,42,48,51] .e) [9,13,22,41,44,46,51] .e)) [9,14,21,37,42,49,57] (.n (.n (.n .e [9,14,21,37,43,48,57] .e) [9,14,21,37,44,47,57] (.n .e [9,14,21,37,45,46,57] .e)) [9,14,21,38,42,48,57] (.n (.n .e [9,14,21,38,44,46,57] .e) [9,14,21,40,42,49,51] .e)))) [9,14,21,40,43,48,51] (.n (.n (.n (.n (.n .e [9,14,21,40,44,47,51] .e) [9,14,21,40,45,46,51] (.n .e [9,14,21,41,42,48,51] .e)) [9,14,21,41,44,46,51] (.n (.n .e [9,14,22,37,42,48,57] .e) [9,14,22,37,44,46,57] (.n .e [9,14,22,40,42,48,51] .e))) [9,14,22,40,44,46,51] (.n (.n (.n .e [10,13,21,37,42,49,57] .e) [10,13,21,37,43,48,57] (.n .e [10,13,21,37,44,47,57] .e)) [10,13,21,37,45,46,57] (.n (.n .e [10,13,21,38,42,48,57] .e) [10,13,21,38,44,46,57] .e))) [10,13,21,40,42,49,51] (.n (.n (.n (.n .e [10,13,21,40,43,48,51] .e) [10,13,21,40,44,47,51] (.n .e [10,13,21,40,45,46,51] .e)) [10,13,21,41,42,48,51] (.n (.n .e [10,13,21,41,44,46,51] .e) [10,13,22,37,42,48,57] .e)) [10,13,22,37,44,46,57] (.n (.n (.n .e [10,13,22,40,42,48,51] .e) [10,13,22,40,44,46,51] (.n .e [10,14,21,37,42,48,57] .e)) [10,14,21,37,44,46,57] (.n (.n .e [10,14,21,40,42,48,51] .e) [10,14,21,40,44,46,51] .e))))))
set_option maxHeartbeats 0 in
private theorem cT6_41 : T6_41.states.all P6 = true := by decide +kernel
def T6_39 : ST := .n T6_40 [6,17,21,40,43,46,53] T6_41
set_option maxHeartbeats 0 in
private theorem cT6_39 : T6_39.states.all P6 = true := by
  unfold T6_39; rw [all_n, cT6_40, cT6_41] <;> decide +kernel
def T6_31 : ST := .n T6_32 [4,9,21,37,45,46,73] T6_39
set_option maxHeartbeats 0 in
private theorem cT6_31 : T6_31.states.all P6 = true := by
  unfold T6_31; rw [all_n, cT6_32, cT6_39] <;> decide +kernel
def T6_21 : ST := .n T6_22 [2,9,13,38,44,46,86] T6_31
set_option maxHeartbeats 0 in
private theorem cT6_21 : T6_21.states.all P6 = true := by
  unfold T6_21; rw [all_n, cT6_22, cT6_31] <;> decide +kernel
def T6_1 : ST := .n T6_2 [0,13,17,21,40,51,64] T6_21
set_option maxHeartbeats 0 in
private theorem cT6_1 : T6_1.states.all P6 = true := by
  unfold T6_1; rw [all_n, cT6_2, cT6_21] <;> decide +kernel
def T6 : ST := T6_1
private theorem imp6 : ∀ c ∈ T6.states, Impossible 6 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 5) (o := O5) (ho_tab imp5) (List.all_eq_true.mp cT6_1 c hc)
-- budget 7: 1310 live sets
def O6 : List Sig → Bool := fun w => !known T6 w
def P7 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 6 0 (c.map dec) O6 O6)
def T7_6 : ST := (.n (.n (.n (.n (.n (.n .e [0,1,6,9,13,37,61,85] .e) [0,1,6,9,21,37,61,73] .e) [0,1,6,9,29,37,51,61] (.n (.n .e [0,1,6,9,37,42,46,97] .e) [0,1,6,13,21,37,61,67] .e)) [0,1,6,13,25,37,51,61] (.n (.n (.n .e [0,1,6,13,37,42,46,91] .e) [0,1,6,17,21,37,51,61] .e) [0,1,6,17,37,42,46,85] (.n .e [0,1,6,21,37,42,46,79] .e))) [0,1,6,25,37,42,46,73] (.n (.n (.n (.n .e [0,1,6,29,37,42,46,67] .e) [0,1,6,33,37,42,46,51] .e) [0,1,9,13,21,37,51,64] (.n .e [0,1,9,13,37,42,48,85] .e)) [0,1,9,13,37,44,46,85] (.n (.n (.n .e [0,1,9,21,37,42,48,73] .e) [0,1,9,21,37,44,46,73] .e) [0,1,9,29,37,42,48,51] (.n .e [0,1,9,29,37,44,46,51] .e)))) [0,1,13,21,37,42,48,67] (.n (.n (.n (.n (.n .e [0,1,13,21,37,44,46,67] .e) [0,1,13,25,37,42,48,51] .e) [0,1,13,25,37,44,46,51] (.n .e [0,1,17,21,37,42,48,51] .e)) [0,1,17,21,37,44,46,51] (.n (.n (.n .e [0,2,6,9,13,21,37,60] .e) [0,2,6,9,13,21,61,108] .e) [0,2,6,9,13,37,61,84] (.n .e [0,2,6,9,13,37,61,86] .e))) [0,2,6,9,13,37,61,91] (.n (.n (.n (.n .e [0,2,6,9,13,37,61,97] .e) [0,2,6,9,13,37,63,85] .e) [0,2,6,9,13,37,64,85] (.n .e [0,2,6,9,13,38,61,85] .e)) [0,2,6,9,14,37,61,85] (.n (.n (.n .e [0,2,6,9,17,37,61,85] .e) [0,2,6,9,21,37,61,72] .e) [0,2,6,9,21,37,61,74] (.n .e [0,2,6,9,21,37,61,79] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_6 : T7_6.states.all P7 = true := by decide +kernel
def T7_7 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,9,21,37,63,73] .e) [0,2,6,9,21,37,64,73] .e) [0,2,6,9,21,38,61,73] (.n (.n .e [0,2,6,9,22,37,61,73] .e) [0,2,6,9,25,37,61,73] .e)) [0,2,6,9,29,37,50,61] (.n (.n (.n .e [0,2,6,9,29,37,51,63] .e) [0,2,6,9,29,37,51,64] .e) [0,2,6,9,29,37,53,61] (.n .e [0,2,6,9,29,37,57,61] .e))) [0,2,6,9,29,37,61,67] (.n (.n (.n (.n .e [0,2,6,9,29,37,61,73] .e) [0,2,6,9,29,37,61,85] .e) [0,2,6,9,29,37,61,97] (.n .e [0,2,6,9,29,37,61,109] .e)) [0,2,6,9,29,38,51,61] (.n (.n (.n .e [0,2,6,9,29,40,51,61] .e) [0,2,6,9,30,37,51,61] .e) [0,2,6,9,33,37,51,61] (.n .e [0,2,6,9,37,42,46,97] .e)))) [0,2,6,9,37,42,46,98] (.n (.n (.n (.n (.n .e [0,2,6,9,37,42,46,103] .e) [0,2,6,9,37,42,47,97] .e) [0,2,6,9,37,42,48,97] (.n .e [0,2,6,9,37,42,61,97] .e)) [0,2,6,9,37,43,46,97] (.n (.n (.n .e [0,2,6,9,37,44,46,97] .e) [0,2,6,9,37,46,61,97] .e) [0,2,6,9,37,51,61,97] (.n .e [0,2,6,9,37,61,73,85] .e))) [0,2,6,9,37,61,73,97] (.n (.n (.n (.n .e [0,2,6,9,37,61,85,97] .e) [0,2,6,9,37,61,97] .e) [0,2,6,9,38,42,46,97] (.n .e [0,2,6,10,13,37,61,85] .e)) [0,2,6,10,21,37,61,73] (.n (.n (.n .e [0,2,6,10,29,37,51,61] .e) [0,2,6,10,37,42,46,97] .e) [0,2,6,13,17,37,61,85] (.n .e [0,2,6,13,21,37,61,66] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_7 : T7_7.states.all P7 = true := by decide +kernel
def T7_5 : ST := .n T7_6 [0,2,6,9,21,37,61,97] T7_7
set_option maxHeartbeats 0 in
private theorem cT7_5 : T7_5.states.all P7 = true := by
  unfold T7_5; rw [all_n, cT7_6, cT7_7] <;> decide +kernel
def T7_8 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,2,6,13,21,37,61,79] .e) [0,2,6,13,21,37,61,91] .e) [0,2,6,13,21,37,63,67] (.n (.n .e [0,2,6,13,21,37,64,67] .e) [0,2,6,13,21,38,61,67] .e)) [0,2,6,13,22,37,61,67] (.n (.n (.n .e [0,2,6,13,25,37,50,61] .e) [0,2,6,13,25,37,51,63] .e) [0,2,6,13,25,37,51,64] (.n .e [0,2,6,13,25,37,53,61] .e))) [0,2,6,13,25,37,57,61] (.n (.n (.n (.n .e [0,2,6,13,25,37,61,67] .e) [0,2,6,13,25,37,61,73] .e) [0,2,6,13,25,37,61,85] (.n .e [0,2,6,13,25,37,61,91] .e)) [0,2,6,13,25,37,61,109] (.n (.n (.n .e [0,2,6,13,25,38,51,61] .e) [0,2,6,13,25,40,51,61] .e) [0,2,6,13,26,37,51,61] (.n .e [0,2,6,13,29,37,61,67] .e)))) [0,2,6,13,33,37,51,61] (.n (.n (.n (.n (.n .e [0,2,6,13,37,42,46,91] .e) [0,2,6,13,37,42,46,92] .e) [0,2,6,13,37,42,46,103] (.n .e [0,2,6,13,37,42,47,91] .e)) [0,2,6,13,37,42,48,91] (.n (.n (.n .e [0,2,6,13,37,42,61,91] .e) [0,2,6,13,37,43,46,91] .e) [0,2,6,13,37,44,46,91] (.n .e [0,2,6,13,37,46,61,91] .e))) [0,2,6,13,37,51,61,91] (.n (.n (.n (.n .e [0,2,6,13,37,61,67,85] .e) [0,2,6,13,37,61,67,91] .e) [0,2,6,13,37,61,85,91] (.n .e [0,2,6,13,37,61,91] .e)) [0,2,6,13,38,42,46,91] (.n (.n (.n .e [0,2,6,14,21,37,61,67] .e) [0,2,6,14,25,37,51,61] .e) [0,2,6,14,37,42,46,91] (.n .e [0,2,6,17,21,37,50,61] .e))))) [0,2,6,17,21,37,51,63] (.n (.n (.n (.n (.n (.n .e [0,2,6,17,21,37,51,64] .e) [0,2,6,17,21,37,53,61] .e) [0,2,6,17,21,37,57,61] (.n (.n .e [0,2,6,17,21,37,61,67] .e) [0,2,6,17,21,37,61,73] .e)) [0,2,6,17,21,37,61,79] (.n (.n (.n .e [0,2,6,17,21,37,61,85] .e) [0,2,6,17,21,37,61,109] .e) [0,2,6,17,21,38,51,61] (.n .e [0,2,6,17,21,40,51,61] .e))) [0,2,6,17,22,37,51,61] (.n (.n (.n (.n .e [0,2,6,17,25,37,51,61] .e) [0,2,6,17,29,37,51,61] .e) [0,2,6,17,33,37,51,61] (.n .e [0,2,6,17,37,42,46,86] .e)) [0,2,6,17,37,42,46,91] (.n (.n (.n .e [0,2,6,17,37,42,46,97] .e) [0,2,6,17,37,42,46,103] .e) [0,2,6,17,37,42,47,85] (.n .e [0,2,6,17,37,42,48,85] .e)))) [0,2,6,17,37,42,61,85] (.n (.n (.n (.n (.n .e [0,2,6,17,37,43,46,85] .e) [0,2,6,17,37,44,46,85] .e) [0,2,6,17,37,46,61,85] (.n .e [0,2,6,17,37,51,61,85] .e)) [0,2,6,17,37,61,85] (.n (.n (.n .e [0,2,6,17,38,42,46,85] .e) [0,2,6,18,21,37,51,61] .e) [0,2,6,18,37,42,46,85] (.n .e [0,2,6,21,25,37,61,73] .e))) [0,2,6,21,29,37,61,67] (.n (.n (.n (.n .e [0,2,6,21,33,37,51,61] .e) [0,2,6,21,37,42,46,79] .e) [0,2,6,21,37,42,46,80] (.n .e [0,2,6,21,37,42,46,103] .e)) [0,2,6,21,37,42,47,79] (.n (.n (.n .e [0,2,6,21,37,42,48,79] .e) [0,2,6,21,37,42,61,79] .e) [0,2,6,21,37,43,46,79] (.n .e [0,2,6,21,37,44,46,79] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_8 : T7_8.states.all P7 = true := by decide +kernel
def T7_4 : ST := .n T7_5 [0,2,6,13,21,37,61,68] T7_8
set_option maxHeartbeats 0 in
private theorem cT7_4 : T7_4.states.all P7 = true := by
  unfold T7_4; rw [all_n, cT7_5, cT7_8] <;> decide +kernel
def T7_11 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,21,37,51,61,79] .e) [0,2,6,21,37,61,67,73] .e) [0,2,6,21,37,61,67,79] (.n (.n .e [0,2,6,21,37,61,73,79] .e) [0,2,6,21,37,61,79] .e)) [0,2,6,21,38,42,46,79] (.n (.n (.n .e [0,2,6,22,37,42,46,79] .e) [0,2,6,25,29,37,51,61] .e) [0,2,6,25,33,37,51,61] (.n .e [0,2,6,25,37,42,46,74] .e))) [0,2,6,25,37,42,46,79] (.n (.n (.n (.n .e [0,2,6,25,37,42,46,97] .e) [0,2,6,25,37,42,46,103] .e) [0,2,6,25,37,42,47,73] (.n .e [0,2,6,25,37,42,48,73] .e)) [0,2,6,25,37,42,61,73] (.n (.n (.n .e [0,2,6,25,37,43,46,73] .e) [0,2,6,25,37,44,46,73] .e) [0,2,6,25,37,46,61,73] (.n .e [0,2,6,25,37,51,61,73] .e)))) [0,2,6,25,37,61,73] (.n (.n (.n (.n (.n .e [0,2,6,25,38,42,46,73] .e) [0,2,6,26,37,42,46,73] .e) [0,2,6,29,33,37,51,61] (.n .e [0,2,6,29,37,42,46,68] .e)) [0,2,6,29,37,42,46,79] (.n (.n (.n .e [0,2,6,29,37,42,46,91] .e) [0,2,6,29,37,42,46,103] .e) [0,2,6,29,37,42,47,67] (.n .e [0,2,6,29,37,42,48,67] .e))) [0,2,6,29,37,42,61,67] (.n (.n (.n (.n .e [0,2,6,29,37,43,46,67] .e) [0,2,6,29,37,44,46,67] .e) [0,2,6,29,37,46,61,67] (.n .e [0,2,6,29,37,51,61,67] .e)) [0,2,6,29,37,61,67] (.n (.n (.n .e [0,2,6,29,38,42,46,67] .e) [0,2,6,30,37,42,46,67] .e) [0,2,6,33,37,42,46,51] (.n .e [0,2,6,33,37,42,46,53] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_11 : T7_11.states.all P7 = true := by decide +kernel
def T7_12 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,33,37,42,46,67] .e) [0,2,6,33,37,42,46,73] .e) [0,2,6,33,37,42,46,79] (.n (.n .e [0,2,6,33,37,42,46,85] .e) [0,2,6,33,37,42,46,91] .e)) [0,2,6,33,37,42,46,97] (.n (.n (.n .e [0,2,6,33,37,42,46,103] .e) [0,2,6,33,37,42,46,109] .e) [0,2,6,33,37,42,47,51] (.n .e [0,2,6,33,37,42,48,51] .e))) [0,2,6,33,37,42,51,61] (.n (.n (.n (.n .e [0,2,6,33,37,43,46,51] .e) [0,2,6,33,37,44,46,51] .e) [0,2,6,33,37,46,51,61] (.n .e [0,2,6,33,37,51,61] .e)) [0,2,6,33,38,42,46,51] (.n (.n (.n .e [0,2,6,33,40,42,46,51] .e) [0,2,6,34,37,42,46,51] .e) [0,2,6,37,42,46,51,103] (.n .e [0,2,6,37,42,46,67,97] .e)))) [0,2,6,37,42,46,67,103] (.n (.n (.n (.n (.n .e [0,2,6,37,42,46,73,91] .e) [0,2,6,37,42,46,73,103] .e) [0,2,6,37,42,46,79,85] (.n .e [0,2,6,37,42,46,79,91] .e)) [0,2,6,37,42,46,79,97] (.n (.n (.n .e [0,2,6,37,42,46,79,103] .e) [0,2,6,37,42,46,85,103] .e) [0,2,6,37,42,46,91,97] (.n .e [0,2,6,37,42,46,91,103] .e))) [0,2,6,37,42,46,97,103] (.n (.n (.n (.n .e [0,2,6,37,42,46,103] .e) [0,2,8,9,13,37,61,85] .e) [0,2,8,9,21,37,61,73] (.n .e [0,2,8,9,29,37,51,61] .e)) [0,2,8,9,37,42,46,97] (.n (.n (.n .e [0,2,8,13,21,37,61,67] .e) [0,2,8,13,25,37,51,61] .e) [0,2,8,13,37,42,46,91] (.n .e [0,2,8,17,21,37,51,61] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_12 : T7_12.states.all P7 = true := by decide +kernel
def T7_10 : ST := .n T7_11 [0,2,6,33,37,42,46,57] T7_12
set_option maxHeartbeats 0 in
private theorem cT7_10 : T7_10.states.all P7 = true := by
  unfold T7_10; rw [all_n, cT7_11, cT7_12] <;> decide +kernel
def T7_14 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,8,21,37,42,46,79] .e) [0,2,8,25,37,42,46,73] .e) [0,2,8,29,37,42,46,67] (.n (.n .e [0,2,8,33,37,42,46,51] .e) [0,2,9,13,21,37,50,64] .e)) [0,2,9,13,21,37,51,64] (.n (.n (.n .e [0,2,9,13,21,37,51,65] .e) [0,2,9,13,21,37,53,64] .e) [0,2,9,13,21,37,57,64] (.n .e [0,2,9,13,21,37,64,67] .e))) [0,2,9,13,21,37,64,73] (.n (.n (.n (.n .e [0,2,9,13,21,37,64,85] .e) [0,2,9,13,21,37,64,109] .e) [0,2,9,13,21,38,51,64] (.n .e [0,2,9,13,21,40,51,64] .e)) [0,2,9,13,22,37,51,64] (.n (.n (.n .e [0,2,9,13,25,37,51,64] .e) [0,2,9,13,29,37,51,64] .e) [0,2,9,13,37,42,48,86] (.n .e [0,2,9,13,37,42,48,91] .e)))) [0,2,9,13,37,42,48,97] (.n (.n (.n (.n (.n .e [0,2,9,13,37,42,49,85] .e) [0,2,9,13,37,42,64,85] .e) [0,2,9,13,37,43,48,85] (.n .e [0,2,9,13,37,44,46,86] .e)) [0,2,9,13,37,44,46,91] (.n (.n (.n .e [0,2,9,13,37,44,46,97] .e) [0,2,9,13,37,44,47,85] .e) [0,2,9,13,37,44,48,85] (.n .e [0,2,9,13,37,44,61,85] .e))) [0,2,9,13,37,44,64,85] (.n (.n (.n (.n .e [0,2,9,13,37,45,46,85] .e) [0,2,9,13,37,46,64,85] .e) [0,2,9,13,37,48,61,85] (.n .e [0,2,9,13,37,48,64,85] .e)) [0,2,9,13,37,51,64,85] (.n (.n (.n .e [0,2,9,13,37,61,64,85] .e) [0,2,9,13,37,64,85] .e) [0,2,9,13,38,42,48,85] (.n .e [0,2,9,13,38,44,46,85] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_14 : T7_14.states.all P7 = true := by decide +kernel
def T7_15 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,9,14,37,42,48,85] .e) [0,2,9,14,37,44,46,85] .e) [0,2,9,17,21,37,51,64] (.n (.n .e [0,2,9,17,37,42,48,85] .e) [0,2,9,17,37,44,46,85] .e)) [0,2,9,21,29,37,51,64] (.n (.n (.n .e [0,2,9,21,37,42,48,74] .e) [0,2,9,21,37,42,48,79] .e) [0,2,9,21,37,42,48,97] (.n .e [0,2,9,21,37,42,49,73] .e))) [0,2,9,21,37,42,64,73] (.n (.n (.n (.n .e [0,2,9,21,37,43,48,73] .e) [0,2,9,21,37,44,46,74] .e) [0,2,9,21,37,44,46,79] (.n .e [0,2,9,21,37,44,46,97] .e)) [0,2,9,21,37,44,47,73] (.n (.n (.n .e [0,2,9,21,37,44,48,73] .e) [0,2,9,21,37,44,61,73] .e) [0,2,9,21,37,44,64,73] (.n .e [0,2,9,21,37,45,46,73] .e)))) [0,2,9,21,37,46,64,73] (.n (.n (.n (.n (.n .e [0,2,9,21,37,48,61,73] .e) [0,2,9,21,37,48,64,73] .e) [0,2,9,21,37,51,64,73] (.n .e [0,2,9,21,37,61,64,73] .e)) [0,2,9,21,37,64,73] (.n (.n (.n .e [0,2,9,21,38,42,48,73] .e) [0,2,9,21,38,44,46,73] .e) [0,2,9,22,37,42,48,73] (.n .e [0,2,9,22,37,44,46,73] .e))) [0,2,9,25,37,42,48,73] (.n (.n (.n (.n .e [0,2,9,25,37,44,46,73] .e) [0,2,9,29,37,42,48,53] .e) [0,2,9,29,37,42,48,57] (.n .e [0,2,9,29,37,42,48,67] .e)) [0,2,9,29,37,42,48,73] (.n (.n (.n .e [0,2,9,29,37,42,48,85] .e) [0,2,9,29,37,42,48,97] .e) [0,2,9,29,37,42,48,109] (.n .e [0,2,9,29,37,42,49,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_15 : T7_15.states.all P7 = true := by decide +kernel
def T7_13 : ST := .n T7_14 [0,2,9,14,21,37,51,64] T7_15
set_option maxHeartbeats 0 in
private theorem cT7_13 : T7_13.states.all P7 = true := by
  unfold T7_13; rw [all_n, cT7_14, cT7_15] <;> decide +kernel
def T7_9 : ST := .n T7_10 [0,2,8,17,37,42,46,85] T7_13
set_option maxHeartbeats 0 in
private theorem cT7_9 : T7_9.states.all P7 = true := by
  unfold T7_9; rw [all_n, cT7_10, cT7_13] <;> decide +kernel
def T7_3 : ST := .n T7_4 [0,2,6,21,37,46,61,79] T7_9
set_option maxHeartbeats 0 in
private theorem cT7_3 : T7_3.states.all P7 = true := by
  unfold T7_3; rw [all_n, cT7_4, cT7_9] <;> decide +kernel
def T7_19 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,9,29,37,43,48,51] .e) [0,2,9,29,37,44,46,53] .e) [0,2,9,29,37,44,46,57] (.n (.n .e [0,2,9,29,37,44,46,67] .e) [0,2,9,29,37,44,46,73] .e)) [0,2,9,29,37,44,46,85] (.n (.n (.n .e [0,2,9,29,37,44,46,97] .e) [0,2,9,29,37,44,46,109] .e) [0,2,9,29,37,44,47,51] (.n .e [0,2,9,29,37,44,48,51] .e))) [0,2,9,29,37,44,51,61] (.n (.n (.n (.n .e [0,2,9,29,37,44,51,64] .e) [0,2,9,29,37,45,46,51] .e) [0,2,9,29,37,46,51,64] (.n .e [0,2,9,29,37,48,51,61] .e)) [0,2,9,29,37,48,51,64] (.n (.n (.n .e [0,2,9,29,37,51,61,64] .e) [0,2,9,29,37,51,64] .e) [0,2,9,29,38,42,48,51] (.n .e [0,2,9,29,38,44,46,51] .e)))) [0,2,9,29,40,42,48,51] (.n (.n (.n (.n (.n .e [0,2,9,29,40,44,46,51] .e) [0,2,9,30,37,42,48,51] .e) [0,2,9,30,37,44,46,51] (.n .e [0,2,9,33,37,42,48,51] .e)) [0,2,9,33,37,44,46,51] (.n (.n (.n .e [0,2,9,37,42,44,46,97] .e) [0,2,9,37,42,46,48,97] .e) [0,2,9,37,42,48,51,97] (.n .e [0,2,9,37,42,48,73,85] .e))) [0,2,9,37,42,48,73,97] (.n (.n (.n (.n .e [0,2,9,37,42,48,85,97] .e) [0,2,9,37,42,48,97] .e) [0,2,9,37,44,46,51,97] (.n .e [0,2,9,37,44,46,73,85] .e)) [0,2,9,37,44,46,73,97] (.n (.n (.n .e [0,2,9,37,44,46,85,97] .e) [0,2,9,37,44,46,97] .e) [0,2,10,13,21,37,51,64] (.n .e [0,2,10,13,37,42,48,85] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_19 : T7_19.states.all P7 = true := by decide +kernel
def T7_20 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,10,21,37,42,48,73] .e) [0,2,10,21,37,44,46,73] .e) [0,2,10,29,37,42,48,51] (.n (.n .e [0,2,10,29,37,44,46,51] .e) [0,2,13,17,21,37,51,64] .e)) [0,2,13,17,37,42,48,85] (.n (.n (.n .e [0,2,13,17,37,44,46,85] .e) [0,2,13,21,25,37,51,64] .e) [0,2,13,21,37,42,48,68] (.n .e [0,2,13,21,37,42,48,79] .e))) [0,2,13,21,37,42,48,91] (.n (.n (.n (.n .e [0,2,13,21,37,42,49,67] .e) [0,2,13,21,37,42,64,67] .e) [0,2,13,21,37,43,48,67] (.n .e [0,2,13,21,37,44,46,68] .e)) [0,2,13,21,37,44,46,79] (.n (.n (.n .e [0,2,13,21,37,44,46,91] .e) [0,2,13,21,37,44,47,67] .e) [0,2,13,21,37,44,48,67] (.n .e [0,2,13,21,37,44,61,67] .e)))) [0,2,13,21,37,44,64,67] (.n (.n (.n (.n (.n .e [0,2,13,21,37,45,46,67] .e) [0,2,13,21,37,46,64,67] .e) [0,2,13,21,37,48,61,67] (.n .e [0,2,13,21,37,48,64,67] .e)) [0,2,13,21,37,51,64,67] (.n (.n (.n .e [0,2,13,21,37,61,64,67] .e) [0,2,13,21,37,64,67] .e) [0,2,13,21,38,42,48,67] (.n .e [0,2,13,21,38,44,46,67] .e))) [0,2,13,22,37,42,48,67] (.n (.n (.n (.n .e [0,2,13,22,37,44,46,67] .e) [0,2,13,25,37,42,48,53] .e) [0,2,13,25,37,42,48,57] (.n .e [0,2,13,25,37,42,48,67] .e)) [0,2,13,25,37,42,48,73] (.n (.n (.n .e [0,2,13,25,37,42,48,85] .e) [0,2,13,25,37,42,48,91] .e) [0,2,13,25,37,42,48,109] (.n .e [0,2,13,25,37,42,49,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_20 : T7_20.states.all P7 = true := by decide +kernel
def T7_18 : ST := .n T7_19 [0,2,10,13,37,44,46,85] T7_20
set_option maxHeartbeats 0 in
private theorem cT7_18 : T7_18.states.all P7 = true := by
  unfold T7_18; rw [all_n, cT7_19, cT7_20] <;> decide +kernel
def T7_22 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,13,25,37,43,48,51] .e) [0,2,13,25,37,44,46,53] .e) [0,2,13,25,37,44,46,57] (.n (.n .e [0,2,13,25,37,44,46,67] .e) [0,2,13,25,37,44,46,73] .e)) [0,2,13,25,37,44,46,85] (.n (.n (.n .e [0,2,13,25,37,44,46,91] .e) [0,2,13,25,37,44,46,109] .e) [0,2,13,25,37,44,47,51] (.n .e [0,2,13,25,37,44,48,51] .e))) [0,2,13,25,37,44,51,61] (.n (.n (.n (.n .e [0,2,13,25,37,44,51,64] .e) [0,2,13,25,37,45,46,51] .e) [0,2,13,25,37,46,51,64] (.n .e [0,2,13,25,37,48,51,61] .e)) [0,2,13,25,37,48,51,64] (.n (.n (.n .e [0,2,13,25,37,51,61,64] .e) [0,2,13,25,37,51,64] .e) [0,2,13,25,38,42,48,51] (.n .e [0,2,13,25,38,44,46,51] .e)))) [0,2,13,25,40,42,48,51] (.n (.n (.n (.n (.n .e [0,2,13,25,40,44,46,51] .e) [0,2,13,26,37,42,48,51] .e) [0,2,13,26,37,44,46,51] (.n .e [0,2,13,29,37,42,48,67] .e)) [0,2,13,29,37,44,46,67] (.n (.n (.n .e [0,2,13,33,37,42,48,51] .e) [0,2,13,33,37,44,46,51] .e) [0,2,13,37,42,44,46,91] (.n .e [0,2,13,37,42,46,48,91] .e))) [0,2,13,37,42,48,51,91] (.n (.n (.n (.n .e [0,2,13,37,42,48,67,85] .e) [0,2,13,37,42,48,67,91] .e) [0,2,13,37,42,48,85,91] (.n .e [0,2,13,37,42,48,91] .e)) [0,2,13,37,44,46,51,91] (.n (.n (.n .e [0,2,13,37,44,46,67,85] .e) [0,2,13,37,44,46,67,91] .e) [0,2,13,37,44,46,85,91] (.n .e [0,2,13,37,44,46,91] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_22 : T7_22.states.all P7 = true := by decide +kernel
def T7_23 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,14,21,37,44,46,67] .e) [0,2,14,25,37,42,48,51] .e) [0,2,14,25,37,44,46,51] (.n (.n .e [0,2,17,21,37,42,48,53] .e) [0,2,17,21,37,42,48,57] .e)) [0,2,17,21,37,42,48,67] (.n (.n (.n .e [0,2,17,21,37,42,48,73] .e) [0,2,17,21,37,42,48,79] .e) [0,2,17,21,37,42,48,85] (.n .e [0,2,17,21,37,42,48,109] .e))) [0,2,17,21,37,42,49,51] (.n (.n (.n (.n .e [0,2,17,21,37,42,51,64] .e) [0,2,17,21,37,43,48,51] .e) [0,2,17,21,37,44,46,53] (.n .e [0,2,17,21,37,44,46,57] .e)) [0,2,17,21,37,44,46,67] (.n (.n (.n .e [0,2,17,21,37,44,46,73] .e) [0,2,17,21,37,44,46,79] .e) [0,2,17,21,37,44,46,85] (.n .e [0,2,17,21,37,44,46,109] .e)))) [0,2,17,21,37,44,47,51] (.n (.n (.n (.n (.n .e [0,2,17,21,37,44,48,51] .e) [0,2,17,21,37,44,51,61] .e) [0,2,17,21,37,44,51,64] (.n .e [0,2,17,21,37,45,46,51] .e)) [0,2,17,21,37,46,51,64] (.n (.n (.n .e [0,2,17,21,37,48,51,61] .e) [0,2,17,21,37,48,51,64] .e) [0,2,17,21,37,51,61,64] (.n .e [0,2,17,21,37,51,64] .e))) [0,2,17,21,38,42,48,51] (.n (.n (.n (.n .e [0,2,17,21,38,44,46,51] .e) [0,2,17,21,40,42,48,51] .e) [0,2,17,21,40,44,46,51] (.n .e [0,2,17,22,37,42,48,51] .e)) [0,2,17,22,37,44,46,51] (.n (.n (.n .e [0,2,17,25,37,42,48,51] .e) [0,2,17,25,37,44,46,51] .e) [0,2,17,29,37,42,48,51] (.n .e [0,2,17,29,37,44,46,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_23 : T7_23.states.all P7 = true := by decide +kernel
def T7_21 : ST := .n T7_22 [0,2,14,21,37,42,48,67] T7_23
set_option maxHeartbeats 0 in
private theorem cT7_21 : T7_21.states.all P7 = true := by
  unfold T7_21; rw [all_n, cT7_22, cT7_23] <;> decide +kernel
def T7_17 : ST := .n T7_18 [0,2,13,25,37,42,51,64] T7_21
set_option maxHeartbeats 0 in
private theorem cT7_17 : T7_17.states.all P7 = true := by
  unfold T7_17; rw [all_n, cT7_18, cT7_21] <;> decide +kernel
def T7_26 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,17,33,37,44,46,51] .e) [0,2,17,37,42,44,46,85] .e) [0,2,17,37,42,46,48,85] (.n (.n .e [0,2,17,37,42,48,51,85] .e) [0,2,17,37,42,48,85] .e)) [0,2,17,37,44,46,51,85] (.n (.n (.n .e [0,2,17,37,44,46,85] .e) [0,2,18,21,37,42,48,51] .e) [0,2,18,21,37,44,46,51] (.n .e [0,2,21,25,37,42,48,73] .e))) [0,2,21,25,37,44,46,73] (.n (.n (.n (.n .e [0,2,21,29,37,42,48,67] .e) [0,2,21,29,37,44,46,67] .e) [0,2,21,33,37,42,48,51] (.n .e [0,2,21,33,37,44,46,51] .e)) [0,2,21,37,42,44,46,79] (.n (.n (.n .e [0,2,21,37,42,46,48,79] .e) [0,2,21,37,42,48,51,79] .e) [0,2,21,37,42,48,67,73] (.n .e [0,2,21,37,42,48,67,79] .e)))) [0,2,21,37,42,48,73,79] (.n (.n (.n (.n (.n .e [0,2,21,37,42,48,79] .e) [0,2,21,37,44,46,51,79] .e) [0,2,21,37,44,46,67,73] (.n .e [0,2,21,37,44,46,67,79] .e)) [0,2,21,37,44,46,73,79] (.n (.n (.n .e [0,2,21,37,44,46,79] .e) [0,2,25,29,37,42,48,51] .e) [0,2,25,29,37,44,46,51] (.n .e [0,2,25,33,37,42,48,51] .e))) [0,2,25,33,37,44,46,51] (.n (.n (.n (.n .e [0,2,25,37,42,44,46,73] .e) [0,2,25,37,42,46,48,73] .e) [0,2,25,37,42,48,51,73] (.n .e [0,2,25,37,42,48,73] .e)) [0,2,25,37,44,46,51,73] (.n (.n (.n .e [0,2,25,37,44,46,73] .e) [0,2,29,33,37,42,48,51] .e) [0,2,29,33,37,44,46,51] (.n .e [0,2,29,37,42,44,46,67] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_26 : T7_26.states.all P7 = true := by decide +kernel
def T7_27 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,29,37,42,48,51,67] .e) [0,2,29,37,42,48,67] .e) [0,2,29,37,44,46,51,67] (.n (.n .e [0,2,29,37,44,46,67] .e) [0,2,33,37,42,44,46,51] .e)) [0,2,33,37,42,46,48,51] (.n (.n (.n .e [0,2,33,37,42,48,51] .e) [0,2,33,37,44,46,51] .e) [0,4,6,9,13,37,61,85] (.n .e [0,4,6,9,21,37,61,73] .e))) [0,4,6,9,29,37,51,61] (.n (.n (.n (.n .e [0,4,6,9,37,42,46,97] .e) [0,4,6,13,21,37,61,67] .e) [0,4,6,13,25,37,51,61] (.n .e [0,4,6,13,37,42,46,91] .e)) [0,4,6,17,21,37,51,61] (.n (.n (.n .e [0,4,6,17,37,42,46,85] .e) [0,4,6,21,37,42,46,79] .e) [0,4,6,25,37,42,46,73] (.n .e [0,4,6,29,37,42,46,67] .e)))) [0,4,6,33,37,42,46,51] (.n (.n (.n (.n (.n .e [0,4,9,13,21,37,51,64] .e) [0,4,9,13,37,42,48,85] .e) [0,4,9,13,37,44,46,85] (.n .e [0,4,9,21,37,42,48,73] .e)) [0,4,9,21,37,44,46,73] (.n (.n (.n .e [0,4,9,29,37,42,48,51] .e) [0,4,9,29,37,44,46,51] .e) [0,4,13,21,37,42,48,67] (.n .e [0,4,13,21,37,44,46,67] .e))) [0,4,13,25,37,42,48,51] (.n (.n (.n (.n .e [0,4,13,25,37,44,46,51] .e) [0,4,17,21,37,42,48,51] .e) [0,4,17,21,37,44,46,51] (.n .e [0,6,9,12,13,37,61,85] .e)) [0,6,9,12,21,37,61,73] (.n (.n (.n .e [0,6,9,12,29,37,51,61] .e) [0,6,9,12,37,42,46,97] .e) [0,6,9,13,16,37,61,85] (.n .e [0,6,9,13,21,37,55,61] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_27 : T7_27.states.all P7 = true := by decide +kernel
def T7_25 : ST := .n T7_26 [0,2,29,37,42,46,48,67] T7_27
set_option maxHeartbeats 0 in
private theorem cT7_25 : T7_25.states.all P7 = true := by
  unfold T7_25; rw [all_n, cT7_26, cT7_27] <;> decide +kernel
def T7_28 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,6,9,13,21,37,57,63] .e) [0,6,9,13,21,37,57,64] .e) [0,6,9,13,21,37,59,61] (.n (.n .e [0,6,9,13,21,37,61,71] .e) [0,6,9,13,21,37,61,77] .e)) [0,6,9,13,21,37,61,89] (.n (.n (.n .e [0,6,9,13,21,37,61,112] .e) [0,6,9,13,21,38,57,61] .e) [0,6,9,13,21,39,51,61] (.n .e [0,6,9,13,21,40,50,61] .e))) [0,6,9,13,21,40,51,63] (.n (.n (.n (.n .e [0,6,9,13,21,40,51,64] .e) [0,6,9,13,21,40,53,61] .e) [0,6,9,13,21,40,57,61] (.n .e [0,6,9,13,21,40,61,67] .e)) [0,6,9,13,21,40,61,73] (.n (.n (.n .e [0,6,9,13,21,40,61,85] .e) [0,6,9,13,21,40,61,109] .e) [0,6,9,13,21,40,61,112] (.n .e [0,6,9,13,21,41,51,61] .e)))) [0,6,9,13,22,37,57,61] (.n (.n (.n (.n (.n .e [0,6,9,13,22,40,51,61] .e) [0,6,9,13,23,37,51,61] .e) [0,6,9,13,24,37,61,85] (.n .e [0,6,9,13,25,37,57,61] .e)) [0,6,9,13,25,40,51,61] (.n (.n (.n .e [0,6,9,13,29,37,57,61] .e) [0,6,9,13,29,40,51,61] .e) [0,6,9,13,37,40,61,85] (.n .e [0,6,9,13,37,42,46,88] .e))) [0,6,9,13,37,57,61,85] (.n (.n (.n (.n .e [0,6,9,13,37,61,85,89] .e) [0,6,9,13,39,42,46,85] .e) [0,6,9,14,21,37,57,61] (.n .e [0,6,9,14,21,40,51,61] .e)) [0,6,9,15,21,37,51,61] (.n (.n (.n .e [0,6,9,15,37,42,46,85] .e) [0,6,9,16,21,37,61,73] .e) [0,6,9,16,29,37,51,61] (.n .e [0,6,9,16,37,42,46,97] .e))))) [0,6,9,17,21,37,57,61] (.n (.n (.n (.n (.n (.n .e [0,6,9,17,21,40,51,61] .e) [0,6,9,21,24,37,61,73] .e) [0,6,9,21,29,37,57,61] (.n (.n .e [0,6,9,21,29,40,51,61] .e) [0,6,9,21,37,40,61,73] .e)) [0,6,9,21,37,42,46,76] (.n (.n (.n .e [0,6,9,21,37,57,61,73] .e) [0,6,9,21,37,61,73,77] .e) [0,6,9,21,39,42,46,73] (.n .e [0,6,9,23,37,42,46,73] .e))) [0,6,9,24,29,37,51,61] (.n (.n (.n (.n .e [0,6,9,24,37,42,46,97] .e) [0,6,9,29,32,37,51,61] .e) [0,6,9,29,37,40,51,61] (.n .e [0,6,9,29,37,42,46,55] .e)) [0,6,9,29,37,42,46,59] (.n (.n (.n .e [0,6,9,29,37,42,46,71] .e) [0,6,9,29,37,42,46,77] .e) [0,6,9,29,37,42,46,89] (.n .e [0,6,9,29,37,42,46,101] .e)))) [0,6,9,29,37,42,46,112] (.n (.n (.n (.n (.n .e [0,6,9,29,37,42,47,57] .e) [0,6,9,29,37,42,48,57] .e) [0,6,9,29,37,42,57,61] (.n .e [0,6,9,29,37,43,46,57] .e)) [0,6,9,29,37,44,46,57] (.n (.n (.n .e [0,6,9,29,37,46,57,61] .e) [0,6,9,29,37,51,57,61] .e) [0,6,9,29,37,57,61] (.n .e [0,6,9,29,38,42,46,57] .e))) [0,6,9,29,39,42,46,51] (.n (.n (.n (.n .e [0,6,9,29,40,42,46,53] .e) [0,6,9,29,40,42,46,57] .e) [0,6,9,29,40,42,46,67] (.n .e [0,6,9,29,40,42,46,73] .e)) [0,6,9,29,40,42,46,85] (.n (.n (.n .e [0,6,9,29,40,42,46,97] .e) [0,6,9,29,40,42,46,109] .e) [0,6,9,29,40,42,46,112] (.n .e [0,6,9,29,40,42,47,51] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_28 : T7_28.states.all P7 = true := by decide +kernel
def T7_24 : ST := .n T7_25 [0,6,9,13,21,37,56,61] T7_28
set_option maxHeartbeats 0 in
private theorem cT7_24 : T7_24.states.all P7 = true := by
  unfold T7_24; rw [all_n, cT7_25, cT7_28] <;> decide +kernel
def T7_16 : ST := .n T7_17 [0,2,17,33,37,42,48,51] T7_24
set_option maxHeartbeats 0 in
private theorem cT7_16 : T7_16.states.all P7 = true := by
  unfold T7_16; rw [all_n, cT7_17, cT7_24] <;> decide +kernel
def T7_2 : ST := .n T7_3 [0,2,9,29,37,42,51,64] T7_16
set_option maxHeartbeats 0 in
private theorem cT7_2 : T7_2.states.all P7 = true := by
  unfold T7_2; rw [all_n, cT7_3, cT7_16] <;> decide +kernel
def T7_32 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,6,9,29,40,42,51,61] .e) [0,6,9,29,40,43,46,51] .e) [0,6,9,29,40,44,46,51] (.n (.n .e [0,6,9,29,40,46,51,61] .e) [0,6,9,29,40,51,61] .e)) [0,6,9,29,41,42,46,51] (.n (.n (.n .e [0,6,9,30,37,42,46,57] .e) [0,6,9,30,40,42,46,51] .e) [0,6,9,31,37,42,46,51] (.n .e [0,6,9,32,37,42,46,97] .e))) [0,6,9,33,37,42,46,57] (.n (.n (.n (.n .e [0,6,9,33,40,42,46,51] .e) [0,6,9,37,40,42,46,97] .e) [0,6,9,37,42,46,57,97] (.n .e [0,6,9,37,42,46,77,97] .e)) [0,6,9,37,42,46,89,97] (.n (.n (.n .e [0,6,9,37,42,46,97,101] .e) [0,6,10,13,21,37,57,61] .e) [0,6,10,13,21,40,51,61] (.n .e [0,6,10,29,37,42,46,57] .e)))) [0,6,10,29,40,42,46,51] (.n (.n (.n (.n (.n .e [0,6,11,13,21,37,51,61] .e) [0,6,11,13,37,42,46,85] .e) [0,6,11,21,37,42,46,73] (.n .e [0,6,11,29,37,42,46,51] .e)) [0,6,12,13,21,37,61,67] (.n (.n (.n .e [0,6,12,13,25,37,51,61] .e) [0,6,12,13,37,42,46,91] .e) [0,6,12,17,21,37,51,61] (.n .e [0,6,12,17,37,42,46,85] .e))) [0,6,12,21,37,42,46,79] (.n (.n (.n (.n .e [0,6,12,25,37,42,46,73] .e) [0,6,12,29,37,42,46,67] .e) [0,6,12,33,37,42,46,51] (.n .e [0,6,13,16,21,37,61,67] .e)) [0,6,13,16,25,37,51,61] (.n (.n (.n .e [0,6,13,16,37,42,46,91] .e) [0,6,13,17,21,37,57,61] .e) [0,6,13,17,21,40,51,61] (.n .e [0,6,13,21,24,37,61,67] .e))))) [0,6,13,21,25,37,57,61] (.n (.n (.n (.n (.n (.n .e [0,6,13,21,25,40,51,61] .e) [0,6,13,21,37,40,61,67] .e) [0,6,13,21,37,42,46,70] (.n (.n .e [0,6,13,21,37,57,61,67] .e) [0,6,13,21,37,61,67,71] .e)) [0,6,13,21,39,42,46,67] (.n (.n (.n .e [0,6,13,23,37,42,46,67] .e) [0,6,13,24,25,37,51,61] .e) [0,6,13,24,37,42,46,91] (.n .e [0,6,13,25,28,37,51,61] .e))) [0,6,13,25,37,40,51,61] (.n (.n (.n (.n .e [0,6,13,25,37,42,46,55] .e) [0,6,13,25,37,42,46,59] .e) [0,6,13,25,37,42,46,71] (.n .e [0,6,13,25,37,42,46,77] .e)) [0,6,13,25,37,42,46,89] (.n (.n (.n .e [0,6,13,25,37,42,46,95] .e) [0,6,13,25,37,42,46,112] .e) [0,6,13,25,37,42,47,57] (.n .e [0,6,13,25,37,42,48,57] .e)))) [0,6,13,25,37,42,57,61] (.n (.n (.n (.n (.n .e [0,6,13,25,37,43,46,57] .e) [0,6,13,25,37,44,46,57] .e) [0,6,13,25,37,46,57,61] (.n .e [0,6,13,25,37,51,57,61] .e)) [0,6,13,25,37,57,61] (.n (.n (.n .e [0,6,13,25,38,42,46,57] .e) [0,6,13,25,39,42,46,51] .e) [0,6,13,25,40,42,46,53] (.n .e [0,6,13,25,40,42,46,57] .e))) [0,6,13,25,40,42,46,67] (.n (.n (.n (.n .e [0,6,13,25,40,42,46,73] .e) [0,6,13,25,40,42,46,85] .e) [0,6,13,25,40,42,46,91] (.n .e [0,6,13,25,40,42,46,109] .e)) [0,6,13,25,40,42,46,112] (.n (.n (.n .e [0,6,13,25,40,42,47,51] .e) [0,6,13,25,40,42,48,51] .e) [0,6,13,25,40,42,51,61] (.n .e [0,6,13,25,40,43,46,51] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_32 : T7_32.states.all P7 = true := by decide +kernel
def T7_33 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,6,13,25,40,46,51,61] .e) [0,6,13,25,40,51,61] .e) [0,6,13,25,41,42,46,51] (.n (.n .e [0,6,13,26,37,42,46,57] .e) [0,6,13,26,40,42,46,51] .e)) [0,6,13,27,37,42,46,51] (.n (.n (.n .e [0,6,13,28,37,42,46,91] .e) [0,6,13,33,37,42,46,57] .e) [0,6,13,33,40,42,46,51] (.n .e [0,6,13,37,40,42,46,91] .e))) [0,6,13,37,42,46,57,91] (.n (.n (.n (.n .e [0,6,13,37,42,46,71,91] .e) [0,6,13,37,42,46,89,91] .e) [0,6,13,37,42,46,91,95] (.n .e [0,6,14,25,37,42,46,57] .e)) [0,6,14,25,40,42,46,51] (.n (.n (.n .e [0,6,15,21,37,42,46,67] .e) [0,6,15,25,37,42,46,51] .e) [0,6,16,17,21,37,51,61] (.n .e [0,6,16,17,37,42,46,85] .e)))) [0,6,16,21,37,42,46,79] (.n (.n (.n (.n (.n .e [0,6,16,25,37,42,46,73] .e) [0,6,16,29,37,42,46,67] .e) [0,6,16,33,37,42,46,51] (.n .e [0,6,17,20,21,37,51,61] .e)) [0,6,17,20,37,42,46,85] (.n (.n (.n .e [0,6,17,21,24,37,51,61] .e) [0,6,17,21,37,40,51,61] .e) [0,6,17,21,37,42,46,55] (.n .e [0,6,17,21,37,42,46,59] .e))) [0,6,17,21,37,42,46,71] (.n (.n (.n (.n .e [0,6,17,21,37,42,46,77] .e) [0,6,17,21,37,42,46,83] .e) [0,6,17,21,37,42,46,89] (.n .e [0,6,17,21,37,42,46,112] .e)) [0,6,17,21,37,42,47,57] (.n (.n (.n .e [0,6,17,21,37,42,48,57] .e) [0,6,17,21,37,42,57,61] .e) [0,6,17,21,37,43,46,57] (.n .e [0,6,17,21,37,44,46,57] .e))))) [0,6,17,21,37,46,57,61] (.n (.n (.n (.n (.n (.n .e [0,6,17,21,37,51,57,61] .e) [0,6,17,21,37,57,61] .e) [0,6,17,21,38,42,46,57] (.n (.n .e [0,6,17,21,39,42,46,51] .e) [0,6,17,21,40,42,46,53] .e)) [0,6,17,21,40,42,46,57] (.n (.n (.n .e [0,6,17,21,40,42,46,67] .e) [0,6,17,21,40,42,46,73] .e) [0,6,17,21,40,42,46,79] (.n .e [0,6,17,21,40,42,46,85] .e))) [0,6,17,21,40,42,46,109] (.n (.n (.n (.n .e [0,6,17,21,40,42,46,112] .e) [0,6,17,21,40,42,47,51] .e) [0,6,17,21,40,42,48,51] (.n .e [0,6,17,21,40,42,51,61] .e)) [0,6,17,21,40,43,46,51] (.n (.n (.n .e [0,6,17,21,40,44,46,51] .e) [0,6,17,21,40,46,51,61] .e) [0,6,17,21,40,51,61] (.n .e [0,6,17,21,41,42,46,51] .e)))) [0,6,17,22,37,42,46,57] (.n (.n (.n (.n (.n .e [0,6,17,22,40,42,46,51] .e) [0,6,17,23,37,42,46,51] .e) [0,6,17,24,37,42,46,85] (.n .e [0,6,17,25,37,42,46,57] .e)) [0,6,17,25,40,42,46,51] (.n (.n (.n .e [0,6,17,29,37,42,46,57] .e) [0,6,17,29,40,42,46,51] .e) [0,6,17,33,37,42,46,57] (.n .e [0,6,17,33,40,42,46,51] .e))) [0,6,17,37,40,42,46,85] (.n (.n (.n (.n .e [0,6,17,37,42,46,57,85] .e) [0,6,17,37,42,46,85,89] .e) [0,6,18,21,37,42,46,57] (.n .e [0,6,18,21,40,42,46,51] .e)) [0,6,19,21,37,42,46,51] (.n (.n (.n .e [0,6,20,21,37,42,46,79] .e) [0,6,20,33,37,42,46,51] .e) [0,6,21,24,37,42,46,79] (.n .e [0,6,21,33,37,42,46,57] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_33 : T7_33.states.all P7 = true := by decide +kernel
def T7_31 : ST := .n T7_32 [0,6,13,25,40,44,46,51] T7_33
set_option maxHeartbeats 0 in
private theorem cT7_31 : T7_31.states.all P7 = true := by
  unfold T7_31; rw [all_n, cT7_32, cT7_33] <;> decide +kernel
def T7_35 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,6,21,37,40,42,46,79] .e) [0,6,21,37,42,46,57,79] .e) [0,6,21,37,42,46,71,79] (.n (.n .e [0,6,21,37,42,46,77,79] .e) [0,6,21,37,42,46,79,83] .e)) [0,6,24,25,37,42,46,73] (.n (.n (.n .e [0,6,24,29,37,42,46,67] .e) [0,6,24,33,37,42,46,51] .e) [0,6,25,28,37,42,46,73] (.n .e [0,6,25,29,37,42,46,57] .e))) [0,6,25,29,40,42,46,51] (.n (.n (.n (.n .e [0,6,25,33,37,42,46,57] .e) [0,6,25,33,40,42,46,51] .e) [0,6,25,37,40,42,46,73] (.n .e [0,6,25,37,42,46,57,73] .e)) [0,6,25,37,42,46,73,77] (.n (.n (.n .e [0,6,28,33,37,42,46,51] .e) [0,6,29,32,37,42,46,67] .e) [0,6,29,33,37,42,46,57] (.n .e [0,6,29,33,40,42,46,51] .e)))) [0,6,29,37,40,42,46,67] (.n (.n (.n (.n (.n .e [0,6,29,37,42,46,57,67] .e) [0,6,29,37,42,46,67,71] .e) [0,6,32,33,37,42,46,51] (.n .e [0,6,33,36,37,42,46,51] .e)) [0,6,33,37,40,42,46,51] (.n (.n (.n .e [0,6,33,37,42,46,51,57] .e) [0,6,33,37,42,46,57] .e) [0,6,33,40,42,46,51] (.n .e [0,8,9,13,21,37,57,61] .e))) [0,8,9,13,21,40,51,61] (.n (.n (.n (.n .e [0,8,9,29,37,42,46,57] .e) [0,8,9,29,40,42,46,51] .e) [0,8,13,25,37,42,46,57] (.n .e [0,8,13,25,40,42,46,51] .e)) [0,8,17,21,37,42,46,57] (.n (.n (.n .e [0,8,17,21,40,42,46,51] .e) [0,9,12,13,21,37,51,64] .e) [0,9,12,13,37,42,48,85] (.n .e [0,9,12,13,37,44,46,85] .e))))) [0,9,12,21,37,42,48,73] (.n (.n (.n (.n (.n (.n .e [0,9,12,21,37,44,46,73] .e) [0,9,12,29,37,42,48,51] .e) [0,9,12,29,37,44,46,51] (.n (.n .e [0,9,13,16,21,37,51,64] .e) [0,9,13,16,37,42,48,85] .e)) [0,9,13,16,37,44,46,85] (.n (.n (.n .e [0,9,13,21,24,37,51,64] .e) [0,9,13,21,37,40,51,64] .e) [0,9,13,21,37,42,48,55] (.n .e [0,9,13,21,37,42,48,59] .e))) [0,9,13,21,37,42,48,71] (.n (.n (.n (.n .e [0,9,13,21,37,42,48,77] .e) [0,9,13,21,37,42,48,89] .e) [0,9,13,21,37,42,48,112] (.n .e [0,9,13,21,37,42,49,57] .e)) [0,9,13,21,37,42,57,64] (.n (.n (.n .e [0,9,13,21,37,43,48,57] .e) [0,9,13,21,37,44,46,55] .e) [0,9,13,21,37,44,46,59] (.n .e [0,9,13,21,37,44,46,71] .e)))) [0,9,13,21,37,44,46,77] (.n (.n (.n (.n (.n .e [0,9,13,21,37,44,46,89] .e) [0,9,13,21,37,44,46,112] .e) [0,9,13,21,37,44,47,57] (.n .e [0,9,13,21,37,44,48,57] .e)) [0,9,13,21,37,44,57,61] (.n (.n (.n .e [0,9,13,21,37,44,57,64] .e) [0,9,13,21,37,45,46,57] .e) [0,9,13,21,37,46,57,64] (.n .e [0,9,13,21,37,48,57,61] .e))) [0,9,13,21,37,48,57,64] (.n (.n (.n (.n .e [0,9,13,21,37,51,57,64] .e) [0,9,13,21,37,57,61,64] .e) [0,9,13,21,37,57,64] (.n .e [0,9,13,21,38,42,48,57] .e)) [0,9,13,21,38,44,46,57] (.n (.n (.n .e [0,9,13,21,39,42,48,51] .e) [0,9,13,21,39,44,46,51] .e) [0,9,13,21,40,42,48,53] (.n .e [0,9,13,21,40,42,48,57] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_35 : T7_35.states.all P7 = true := by decide +kernel
def T7_36 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,9,13,21,40,42,48,73] .e) [0,9,13,21,40,42,48,85] .e) [0,9,13,21,40,42,48,109] (.n (.n .e [0,9,13,21,40,42,48,112] .e) [0,9,13,21,40,42,49,51] .e)) [0,9,13,21,40,42,51,64] (.n (.n (.n .e [0,9,13,21,40,43,48,51] .e) [0,9,13,21,40,44,46,53] .e) [0,9,13,21,40,44,46,57] (.n .e [0,9,13,21,40,44,46,67] .e))) [0,9,13,21,40,44,46,73] (.n (.n (.n (.n .e [0,9,13,21,40,44,46,85] .e) [0,9,13,21,40,44,46,109] .e) [0,9,13,21,40,44,46,112] (.n .e [0,9,13,21,40,44,47,51] .e)) [0,9,13,21,40,44,48,51] (.n (.n (.n .e [0,9,13,21,40,44,51,61] .e) [0,9,13,21,40,44,51,64] .e) [0,9,13,21,40,45,46,51] (.n .e [0,9,13,21,40,46,51,64] .e)))) [0,9,13,21,40,48,51,61] (.n (.n (.n (.n (.n .e [0,9,13,21,40,48,51,64] .e) [0,9,13,21,40,51,61,64] .e) [0,9,13,21,40,51,64] (.n .e [0,9,13,21,41,42,48,51] .e)) [0,9,13,21,41,44,46,51] (.n (.n (.n .e [0,9,13,22,37,42,48,57] .e) [0,9,13,22,37,44,46,57] .e) [0,9,13,22,40,42,48,51] (.n .e [0,9,13,22,40,44,46,51] .e))) [0,9,13,23,37,42,48,51] (.n (.n (.n (.n .e [0,9,13,23,37,44,46,51] .e) [0,9,13,24,37,42,48,85] .e) [0,9,13,24,37,44,46,85] (.n .e [0,9,13,25,37,42,48,57] .e)) [0,9,13,25,37,44,46,57] (.n (.n (.n .e [0,9,13,25,40,42,48,51] .e) [0,9,13,25,40,44,46,51] .e) [0,9,13,29,37,42,48,57] (.n .e [0,9,13,29,37,44,46,57] .e))))) [0,9,13,29,40,42,48,51] (.n (.n (.n (.n (.n (.n .e [0,9,13,29,40,44,46,51] .e) [0,9,13,37,40,42,48,85] .e) [0,9,13,37,40,44,46,85] (.n (.n .e [0,9,13,37,42,48,57,85] .e) [0,9,13,37,42,48,85,89] .e)) [0,9,13,37,44,46,57,85] (.n (.n (.n .e [0,9,13,37,44,46,85,89] .e) [0,9,14,21,37,42,48,57] .e) [0,9,14,21,37,44,46,57] (.n .e [0,9,14,21,40,42,48,51] .e))) [0,9,14,21,40,44,46,51] (.n (.n (.n (.n .e [0,9,15,21,37,42,48,51] .e) [0,9,15,21,37,44,46,51] .e) [0,9,16,21,37,42,48,73] (.n .e [0,9,16,21,37,44,46,73] .e)) [0,9,16,29,37,42,48,51] (.n (.n (.n .e [0,9,16,29,37,44,46,51] .e) [0,9,17,21,37,42,48,57] .e) [0,9,17,21,37,44,46,57] (.n .e [0,9,17,21,40,42,48,51] .e)))) [0,9,17,21,40,44,46,51] (.n (.n (.n (.n (.n .e [0,9,21,24,37,42,48,73] .e) [0,9,21,24,37,44,46,73] .e) [0,9,21,29,37,42,48,57] (.n .e [0,9,21,29,37,44,46,57] .e)) [0,9,21,29,40,42,48,51] (.n (.n (.n .e [0,9,21,29,40,44,46,51] .e) [0,9,21,37,40,42,48,73] .e) [0,9,21,37,40,44,46,73] (.n .e [0,9,21,37,42,48,57,73] .e))) [0,9,21,37,42,48,73,77] (.n (.n (.n (.n .e [0,9,21,37,44,46,57,73] .e) [0,9,21,37,44,46,73,77] .e) [0,9,24,29,37,42,48,51] (.n .e [0,9,24,29,37,44,46,51] .e)) [0,9,29,32,37,42,48,51] (.n (.n (.n .e [0,9,29,32,37,44,46,51] .e) [0,9,29,37,40,42,48,51] .e) [0,9,29,37,40,44,46,51] (.n .e [0,9,29,37,42,44,46,57] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_36 : T7_36.states.all P7 = true := by decide +kernel
def T7_34 : ST := .n T7_35 [0,9,13,21,40,42,48,67] T7_36
set_option maxHeartbeats 0 in
private theorem cT7_34 : T7_34.states.all P7 = true := by
  unfold T7_34; rw [all_n, cT7_35, cT7_36] <;> decide +kernel
def T7_30 : ST := .n T7_31 [0,6,21,33,40,42,46,51] T7_34
set_option maxHeartbeats 0 in
private theorem cT7_30 : T7_30.states.all P7 = true := by
  unfold T7_30; rw [all_n, cT7_31, cT7_34] <;> decide +kernel
def T7_39 : ST := (.n (.n (.n (.n (.n (.n (.n .e [0,9,29,37,42,48,51,57] .e) [0,9,29,37,42,48,57] .e) [0,9,29,37,44,46,51,57] (.n (.n .e [0,9,29,37,44,46,57] .e) [0,9,29,40,42,44,46,51] .e)) [0,9,29,40,42,46,48,51] (.n (.n (.n .e [0,9,29,40,42,48,51] .e) [0,9,29,40,44,46,51] .e) [0,10,13,21,37,42,48,57] (.n .e [0,10,13,21,37,44,46,57] .e))) [0,10,13,21,40,42,48,51] (.n (.n (.n (.n .e [0,10,13,21,40,44,46,51] .e) [0,11,13,21,37,42,48,51] .e) [0,11,13,21,37,44,46,51] (.n .e [0,12,13,21,37,42,48,67] .e)) [0,12,13,21,37,44,46,67] (.n (.n (.n .e [0,12,13,25,37,42,48,51] .e) [0,12,13,25,37,44,46,51] .e) [0,12,17,21,37,42,48,51] (.n .e [0,12,17,21,37,44,46,51] .e)))) [0,13,16,21,37,42,48,67] (.n (.n (.n (.n (.n .e [0,13,16,21,37,44,46,67] .e) [0,13,16,25,37,42,48,51] .e) [0,13,16,25,37,44,46,51] (.n .e [0,13,17,21,37,42,48,57] .e)) [0,13,17,21,37,44,46,57] (.n (.n (.n .e [0,13,17,21,40,42,48,51] .e) [0,13,17,21,40,44,46,51] .e) [0,13,21,24,37,42,48,67] (.n .e [0,13,21,24,37,44,46,67] .e))) [0,13,21,25,37,42,48,57] (.n (.n (.n (.n .e [0,13,21,25,37,44,46,57] .e) [0,13,21,25,40,42,48,51] .e) [0,13,21,25,40,44,46,51] (.n .e [0,13,21,37,40,42,48,67] .e)) [0,13,21,37,40,44,46,67] (.n (.n (.n .e [0,13,21,37,42,48,57,67] .e) [0,13,21,37,42,48,67,71] .e) [0,13,21,37,44,46,57,67] (.n .e [0,13,21,37,44,46,67,71] .e))))) [0,13,24,25,37,42,48,51] (.n (.n (.n (.n (.n (.n .e [0,13,24,25,37,44,46,51] .e) [0,13,25,28,37,42,48,51] .e) [0,13,25,28,37,44,46,51] (.n (.n .e [0,13,25,37,40,42,48,51] .e) [0,13,25,37,40,44,46,51] .e)) [0,13,25,37,42,44,46,57] (.n (.n (.n .e [0,13,25,37,42,46,48,57] .e) [0,13,25,37,42,48,51,57] .e) [0,13,25,37,42,48,57] (.n .e [0,13,25,37,44,46,51,57] .e))) [0,13,25,37,44,46,57] (.n (.n (.n (.n .e [0,13,25,40,42,44,46,51] .e) [0,13,25,40,42,46,48,51] .e) [0,13,25,40,42,48,51] (.n .e [0,13,25,40,44,46,51] .e)) [0,16,17,21,37,42,48,51] (.n (.n (.n .e [0,16,17,21,37,44,46,51] .e) [0,17,20,21,37,42,48,51] .e) [0,17,20,21,37,44,46,51] (.n .e [0,17,21,24,37,42,48,51] .e)))) [0,17,21,24,37,44,46,51] (.n (.n (.n (.n (.n .e [0,17,21,37,40,42,48,51] .e) [0,17,21,37,40,44,46,51] .e) [0,17,21,37,42,44,46,57] (.n .e [0,17,21,37,42,46,48,57] .e)) [0,17,21,37,42,48,51,57] (.n (.n (.n .e [0,17,21,37,42,48,57] .e) [0,17,21,37,44,46,51,57] .e) [0,17,21,37,44,46,57] (.n .e [0,17,21,40,42,44,46,51] .e))) [0,17,21,40,42,46,48,51] (.n (.n (.n (.n .e [0,17,21,40,42,48,51] .e) [0,17,21,40,44,46,51] .e) [2,6,9,13,21,37,52,61] (.n .e [2,6,9,13,21,37,53,63] .e)) [2,6,9,13,21,38,51,63] (.n (.n (.n .e [2,6,9,13,21,38,53,61] .e) [2,6,9,13,22,37,51,63] .e) [2,6,9,13,22,38,51,61] (.n .e [2,6,9,13,37,42,47,86] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_39 : T7_39.states.all P7 = true := by decide +kernel
def T7_41 : ST := (.n (.n (.n (.n (.n (.n .e [2,6,9,13,37,43,47,85] .e) [2,6,9,13,38,42,46,86] .e) [2,6,9,13,38,42,47,85] (.n (.n .e [2,6,9,13,38,43,46,85] .e) [2,6,9,14,21,37,51,63] .e)) [2,6,9,14,21,38,51,61] (.n (.n (.n .e [2,6,9,14,22,37,51,61] .e) [2,6,9,14,37,42,47,85] .e) [2,6,9,14,37,43,46,85] (.n .e [2,6,9,14,38,42,46,85] .e))) [2,6,9,21,37,42,47,74] (.n (.n (.n (.n .e [2,6,9,21,37,43,46,74] .e) [2,6,9,21,37,43,47,73] .e) [2,6,9,21,38,42,46,74] (.n .e [2,6,9,21,38,42,47,73] .e)) [2,6,9,21,38,43,46,73] (.n (.n (.n .e [2,6,9,22,37,42,47,73] .e) [2,6,9,22,37,43,46,73] .e) [2,6,9,22,38,42,46,73] (.n .e [2,6,9,29,37,42,47,53] .e)))) [2,6,9,29,37,43,46,53] (.n (.n (.n (.n (.n .e [2,6,9,29,37,43,47,51] .e) [2,6,9,29,38,42,46,53] .e) [2,6,9,29,38,42,47,51] (.n .e [2,6,9,29,38,43,46,51] .e)) [2,6,9,30,37,42,47,51] (.n (.n (.n .e [2,6,9,30,37,43,46,51] .e) [2,6,9,30,38,42,46,51] .e) [2,6,10,13,21,37,51,63] (.n .e [2,6,10,13,21,38,51,61] .e))) [2,6,10,13,22,37,51,61] (.n (.n (.n (.n .e [2,6,10,13,37,42,47,85] .e) [2,6,10,13,37,43,46,85] .e) [2,6,10,13,38,42,46,85] (.n .e [2,6,10,14,21,37,51,61] .e)) [2,6,10,14,37,42,46,85] (.n (.n (.n .e [2,6,10,21,37,42,47,73] .e) [2,6,10,21,37,43,46,73] .e) [2,6,10,21,38,42,46,73] (.n .e [2,6,10,22,37,42,46,73] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_41 : T7_41.states.all P7 = true := by decide +kernel
def T7_42 : ST := (.n (.n (.n (.n (.n (.n .e [2,6,10,29,37,43,46,51] .e) [2,6,10,29,38,42,46,51] .e) [2,6,10,30,37,42,46,51] (.n (.n .e [2,6,13,21,37,42,47,68] .e) [2,6,13,21,37,43,46,68] .e)) [2,6,13,21,37,43,47,67] (.n (.n (.n .e [2,6,13,21,38,42,46,68] .e) [2,6,13,21,38,42,47,67] .e) [2,6,13,21,38,43,46,67] (.n .e [2,6,13,22,37,42,47,67] .e))) [2,6,13,22,37,43,46,67] (.n (.n (.n (.n .e [2,6,13,22,38,42,46,67] .e) [2,6,13,25,37,42,47,53] .e) [2,6,13,25,37,43,46,53] (.n .e [2,6,13,25,37,43,47,51] .e)) [2,6,13,25,38,42,46,53] (.n (.n (.n .e [2,6,13,25,38,42,47,51] .e) [2,6,13,25,38,43,46,51] .e) [2,6,13,26,37,42,47,51] (.n .e [2,6,13,26,37,43,46,51] .e)))) [2,6,13,26,38,42,46,51] (.n (.n (.n (.n (.n .e [2,6,14,21,37,42,47,67] .e) [2,6,14,21,37,43,46,67] .e) [2,6,14,21,38,42,46,67] (.n .e [2,6,14,22,37,42,46,67] .e)) [2,6,14,25,37,42,47,51] (.n (.n (.n .e [2,6,14,25,37,43,46,51] .e) [2,6,14,25,38,42,46,51] .e) [2,6,14,26,37,42,46,51] (.n .e [2,6,17,21,37,42,47,53] .e))) [2,6,17,21,37,43,46,53] (.n (.n (.n (.n .e [2,6,17,21,37,43,47,51] .e) [2,6,17,21,38,42,46,53] .e) [2,6,17,21,38,42,47,51] (.n .e [2,6,17,21,38,43,46,51] .e)) [2,6,17,22,37,42,47,51] (.n (.n (.n .e [2,6,17,22,37,43,46,51] .e) [2,6,17,22,38,42,46,51] .e) [2,6,18,21,37,42,47,51] (.n .e [2,6,18,21,37,43,46,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_42 : T7_42.states.all P7 = true := by decide +kernel
def T7_40 : ST := .n T7_41 [2,6,10,29,37,42,47,51] T7_42
set_option maxHeartbeats 0 in
private theorem cT7_40 : T7_40.states.all P7 = true := by
  unfold T7_40; rw [all_n, cT7_41, cT7_42] <;> decide +kernel
def T7_38 : ST := .n T7_39 [2,6,9,13,37,43,46,86] T7_40
set_option maxHeartbeats 0 in
private theorem cT7_38 : T7_38.states.all P7 = true := by
  unfold T7_38; rw [all_n, cT7_39, cT7_40] <;> decide +kernel
def T7_45 : ST := (.n (.n (.n (.n (.n (.n .e [2,6,18,22,37,42,46,51] .e) [2,8,9,13,21,37,53,61] .e) [2,8,9,13,21,38,51,61] (.n (.n .e [2,8,9,13,22,37,51,61] .e) [2,8,9,13,37,42,46,86] .e)) [2,8,9,13,38,42,46,85] (.n (.n (.n .e [2,8,9,14,21,37,51,61] .e) [2,8,9,14,37,42,46,85] .e) [2,8,9,21,37,42,46,74] (.n .e [2,8,9,21,38,42,46,73] .e))) [2,8,9,22,37,42,46,73] (.n (.n (.n (.n .e [2,8,9,29,37,42,46,53] .e) [2,8,9,29,38,42,46,51] .e) [2,8,9,30,37,42,46,51] (.n .e [2,8,10,13,21,37,51,61] .e)) [2,8,10,13,37,42,46,85] (.n (.n (.n .e [2,8,10,21,37,42,46,73] .e) [2,8,10,29,37,42,46,51] .e) [2,8,13,21,37,42,46,68] (.n .e [2,8,13,21,38,42,46,67] .e)))) [2,8,13,22,37,42,46,67] (.n (.n (.n (.n (.n .e [2,8,13,25,37,42,46,53] .e) [2,8,13,25,38,42,46,51] .e) [2,8,13,26,37,42,46,51] (.n .e [2,8,14,21,37,42,46,67] .e)) [2,8,14,25,37,42,46,51] (.n (.n (.n .e [2,8,17,21,37,42,46,53] .e) [2,8,17,21,38,42,46,51] .e) [2,8,17,22,37,42,46,51] (.n .e [2,8,18,21,37,42,46,51] .e))) [2,9,13,21,37,42,49,53] (.n (.n (.n (.n .e [2,9,13,21,37,43,48,53] .e) [2,9,13,21,37,44,47,53] .e) [2,9,13,21,37,45,46,53] (.n .e [2,9,13,21,38,42,48,53] .e)) [2,9,13,21,38,42,49,51] (.n (.n (.n .e [2,9,13,21,38,43,48,51] .e) [2,9,13,21,38,44,46,53] .e) [2,9,13,21,38,44,47,51] (.n .e [2,9,13,21,38,45,46,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_45 : T7_45.states.all P7 = true := by decide +kernel
def T7_46 : ST := (.n (.n (.n (.n (.n (.n .e [2,9,13,22,37,43,48,51] .e) [2,9,13,22,37,44,47,51] .e) [2,9,13,22,37,45,46,51] (.n (.n .e [2,9,13,22,38,42,48,51] .e) [2,9,13,22,38,44,46,51] .e)) [2,9,14,21,37,42,49,51] (.n (.n (.n .e [2,9,14,21,37,43,48,51] .e) [2,9,14,21,37,44,47,51] .e) [2,9,14,21,37,45,46,51] (.n .e [2,9,14,21,38,42,48,51] .e))) [2,9,14,21,38,44,46,51] (.n (.n (.n (.n .e [2,9,14,22,37,42,48,51] .e) [2,9,14,22,37,44,46,51] .e) [2,10,13,21,37,42,49,51] (.n .e [2,10,13,21,37,43,48,51] .e)) [2,10,13,21,37,44,47,51] (.n (.n (.n .e [2,10,13,21,37,45,46,51] .e) [2,10,13,21,38,42,48,51] .e) [2,10,13,21,38,44,46,51] (.n .e [2,10,13,22,37,42,48,51] .e)))) [2,10,13,22,37,44,46,51] (.n (.n (.n (.n (.n .e [2,10,14,21,37,42,48,51] .e) [2,10,14,21,37,44,46,51] .e) [3,6,9,13,21,37,51,61] (.n .e [3,6,9,13,37,42,46,85] .e)) [3,6,9,21,37,42,46,73] (.n (.n (.n .e [3,6,9,29,37,42,46,51] .e) [3,6,13,21,37,42,46,67] .e) [3,6,13,25,37,42,46,51] (.n .e [3,6,17,21,37,42,46,51] .e))) [3,9,13,21,37,42,48,51] (.n (.n (.n (.n .e [3,9,13,21,37,44,46,51] .e) [4,6,9,13,21,37,51,63] .e) [4,6,9,13,22,37,51,61] (.n .e [4,6,9,13,37,42,47,85] .e)) [4,6,9,13,37,43,46,85] (.n (.n (.n .e [4,6,9,14,21,37,51,61] .e) [4,6,9,14,37,42,46,85] .e) [4,6,9,21,37,42,47,73] (.n .e [4,6,9,21,37,43,46,73] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_46 : T7_46.states.all P7 = true := by decide +kernel
def T7_44 : ST := .n T7_45 [2,9,13,22,37,42,49,51] T7_46
set_option maxHeartbeats 0 in
private theorem cT7_44 : T7_44.states.all P7 = true := by
  unfold T7_44; rw [all_n, cT7_45, cT7_46] <;> decide +kernel
def T7_47 : ST := (.n (.n (.n (.n (.n (.n (.n .e [4,6,9,29,37,42,47,51] .e) [4,6,9,29,37,43,46,51] .e) [4,6,9,30,37,42,46,51] (.n (.n .e [4,6,10,13,21,37,51,61] .e) [4,6,10,13,37,42,46,85] .e)) [4,6,10,21,37,42,46,73] (.n (.n (.n .e [4,6,10,29,37,42,46,51] .e) [4,6,13,21,37,42,47,67] .e) [4,6,13,21,37,43,46,67] (.n .e [4,6,13,22,37,42,46,67] .e))) [4,6,13,25,37,42,47,51] (.n (.n (.n (.n .e [4,6,13,25,37,43,46,51] .e) [4,6,13,26,37,42,46,51] .e) [4,6,14,21,37,42,46,67] (.n .e [4,6,14,25,37,42,46,51] .e)) [4,6,17,21,37,42,47,51] (.n (.n (.n .e [4,6,17,21,37,43,46,51] .e) [4,6,17,22,37,42,46,51] .e) [4,6,18,21,37,42,46,51] (.n .e [4,8,9,13,21,37,51,61] .e)))) [4,8,9,13,37,42,46,85] (.n (.n (.n (.n (.n .e [4,8,9,21,37,42,46,73] .e) [4,8,9,29,37,42,46,51] .e) [4,8,13,21,37,42,46,67] (.n .e [4,8,13,25,37,42,46,51] .e)) [4,8,17,21,37,42,46,51] (.n (.n (.n .e [4,9,13,21,37,42,49,51] .e) [4,9,13,21,37,43,48,51] .e) [4,9,13,21,37,44,47,51] (.n .e [4,9,13,21,37,45,46,51] .e))) [4,9,13,22,37,42,48,51] (.n (.n (.n (.n .e [4,9,13,22,37,44,46,51] .e) [4,9,14,21,37,42,48,51] .e) [4,9,14,21,37,44,46,51] (.n .e [4,10,13,21,37,42,48,51] .e)) [4,10,13,21,37,44,46,51] (.n (.n (.n .e [6,9,13,21,37,42,47,59] .e) [6,9,13,21,37,43,46,59] .e) [6,9,13,21,37,43,47,57] (.n .e [6,9,13,21,38,42,47,57] .e))))) [6,9,13,21,38,43,46,57] (.n (.n (.n (.n (.n (.n .e [6,9,13,21,40,42,47,53] .e) [6,9,13,21,40,43,46,53] .e) [6,9,13,21,40,43,47,51] (.n .e [6,9,13,21,41,42,47,51] .e)) [6,9,13,21,41,43,46,51] (.n (.n (.n .e [6,9,13,22,37,42,47,57] .e) [6,9,13,22,37,43,46,57] .e) [6,9,13,22,38,42,46,57] (.n .e [6,9,13,22,40,42,47,51] .e))) [6,9,13,22,40,43,46,51] (.n (.n (.n (.n .e [6,9,13,22,41,42,46,51] .e) [6,9,14,21,37,42,47,57] .e) [6,9,14,21,37,43,46,57] (.n .e [6,9,14,21,38,42,46,57] .e)) [6,9,14,21,40,42,47,51] (.n (.n (.n .e [6,9,14,21,40,43,46,51] .e) [6,9,14,21,41,42,46,51] .e) [6,9,14,22,37,42,46,57] (.n .e [6,9,14,22,40,42,46,51] .e)))) [6,10,13,21,37,42,47,57] (.n (.n (.n (.n (.n .e [6,10,13,21,37,43,46,57] .e) [6,10,13,21,38,42,46,57] .e) [6,10,13,21,40,42,47,51] (.n .e [6,10,13,21,40,43,46,51] .e)) [6,10,13,21,41,42,46,51] (.n (.n (.n .e [6,10,13,22,37,42,46,57] .e) [6,10,13,22,40,42,46,51] .e) [6,10,14,21,37,42,46,57] (.n .e [6,10,14,21,40,42,46,51] .e))) [8,9,13,21,37,42,46,59] (.n (.n (.n (.n .e [8,9,13,21,38,42,46,57] .e) [8,9,13,21,40,42,46,53] .e) [8,9,13,21,41,42,46,51] (.n .e [8,9,13,22,37,42,46,57] .e)) [8,9,13,22,40,42,46,51] (.n (.n (.n .e [8,9,14,21,37,42,46,57] .e) [8,9,14,21,40,42,46,51] .e) [8,10,13,21,37,42,46,57] (.n .e [8,10,13,21,40,42,46,51] .e))))))
set_option maxHeartbeats 0 in
private theorem cT7_47 : T7_47.states.all P7 = true := by decide +kernel
def T7_43 : ST := .n T7_44 [4,6,9,22,37,42,46,73] T7_47
set_option maxHeartbeats 0 in
private theorem cT7_43 : T7_43.states.all P7 = true := by
  unfold T7_43; rw [all_n, cT7_44, cT7_47] <;> decide +kernel
def T7_37 : ST := .n T7_38 [2,6,18,21,38,42,46,51] T7_43
set_option maxHeartbeats 0 in
private theorem cT7_37 : T7_37.states.all P7 = true := by
  unfold T7_37; rw [all_n, cT7_38, cT7_43] <;> decide +kernel
def T7_29 : ST := .n T7_30 [0,9,29,37,42,46,48,57] T7_37
set_option maxHeartbeats 0 in
private theorem cT7_29 : T7_29.states.all P7 = true := by
  unfold T7_29; rw [all_n, cT7_30, cT7_37] <;> decide +kernel
def T7_1 : ST := .n T7_2 [0,6,9,29,40,42,48,51] T7_29
set_option maxHeartbeats 0 in
private theorem cT7_1 : T7_1.states.all P7 = true := by
  unfold T7_1; rw [all_n, cT7_2, cT7_29] <;> decide +kernel
def T7 : ST := T7_1
private theorem imp7 : ∀ c ∈ T7.states, Impossible 7 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 6) (o := O6) (ho_tab imp6) (List.all_eq_true.mp cT7_1 c hc)
-- budget 8: 403 live sets
def O7 : List Sig → Bool := fun w => !known T7 w
def P8 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 7 0 (c.map dec) O7 O7)
def T8_4 : ST := (.n (.n (.n (.n (.n (.n .e [0,1,6,9,13,21,37,51,61] .e) [0,1,6,9,13,37,42,46,85] (.n .e [0,1,6,9,21,37,42,46,73] .e)) [0,1,6,9,29,37,42,46,51] (.n (.n .e [0,1,6,13,21,37,42,46,67] .e) [0,1,6,13,25,37,42,46,51] .e)) [0,1,6,17,21,37,42,46,51] (.n (.n (.n .e [0,1,9,13,21,37,42,48,51] .e) [0,1,9,13,21,37,44,46,51] .e) [0,2,6,9,13,21,37,50,61] (.n (.n .e [0,2,6,9,13,21,37,51,63] .e) [0,2,6,9,13,21,37,51,64] .e))) [0,2,6,9,13,21,37,53,61] (.n (.n (.n (.n .e [0,2,6,9,13,21,37,57,61] .e) [0,2,6,9,13,21,37,61,67] (.n .e [0,2,6,9,13,21,37,61,73] .e)) [0,2,6,9,13,21,37,61,85] (.n (.n .e [0,2,6,9,13,21,37,61,109] .e) [0,2,6,9,13,21,38,51,61] .e)) [0,2,6,9,13,21,40,51,61] (.n (.n (.n .e [0,2,6,9,13,22,37,51,61] .e) [0,2,6,9,13,25,37,51,61] .e) [0,2,6,9,13,29,37,51,61] (.n (.n .e [0,2,6,9,13,37,42,46,86] .e) [0,2,6,9,13,37,42,46,91] .e)))) [0,2,6,9,13,37,42,46,97] (.n (.n (.n (.n (.n .e [0,2,6,9,13,37,42,47,85] .e) [0,2,6,9,13,37,42,48,85] (.n .e [0,2,6,9,13,37,42,61,85] .e)) [0,2,6,9,13,37,43,46,85] (.n (.n .e [0,2,6,9,13,37,44,46,85] .e) [0,2,6,9,13,37,46,61,85] .e)) [0,2,6,9,13,37,51,61,85] (.n (.n (.n .e [0,2,6,9,13,37,61,85] .e) [0,2,6,9,13,38,42,46,85] .e) [0,2,6,9,14,21,37,51,61] (.n (.n .e [0,2,6,9,14,37,42,46,85] .e) [0,2,6,9,17,21,37,51,61] .e))) [0,2,6,9,17,37,42,46,85] (.n (.n (.n (.n .e [0,2,6,9,21,29,37,51,61] .e) [0,2,6,9,21,37,42,46,74] .e) [0,2,6,9,21,37,42,46,79] (.n (.n .e [0,2,6,9,21,37,42,46,97] .e) [0,2,6,9,21,37,42,47,73] .e)) [0,2,6,9,21,37,42,48,73] (.n (.n (.n .e [0,2,6,9,21,37,42,61,73] .e) [0,2,6,9,21,37,43,46,73] .e) [0,2,6,9,21,37,44,46,73] (.n (.n .e [0,2,6,9,21,37,46,61,73] .e) [0,2,6,9,21,37,51,61,73] .e)))))
set_option maxHeartbeats 0 in
private theorem cT8_4 : T8_4.states.all P8 = true := by decide +kernel
def T8_5 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,9,21,38,42,46,73] .e) [0,2,6,9,22,37,42,46,73] (.n .e [0,2,6,9,25,37,42,46,73] .e)) [0,2,6,9,29,37,42,46,53] (.n (.n .e [0,2,6,9,29,37,42,46,57] .e) [0,2,6,9,29,37,42,46,67] .e)) [0,2,6,9,29,37,42,46,73] (.n (.n (.n .e [0,2,6,9,29,37,42,46,85] .e) [0,2,6,9,29,37,42,46,97] .e) [0,2,6,9,29,37,42,46,109] (.n (.n .e [0,2,6,9,29,37,42,47,51] .e) [0,2,6,9,29,37,42,48,51] .e))) [0,2,6,9,29,37,42,51,61] (.n (.n (.n (.n .e [0,2,6,9,29,37,43,46,51] .e) [0,2,6,9,29,37,44,46,51] .e) [0,2,6,9,29,37,46,51,61] (.n (.n .e [0,2,6,9,29,37,51,61] .e) [0,2,6,9,29,38,42,46,51] .e)) [0,2,6,9,29,40,42,46,51] (.n (.n (.n .e [0,2,6,9,30,37,42,46,51] .e) [0,2,6,9,33,37,42,46,51] .e) [0,2,6,9,37,42,46,51,97] (.n (.n .e [0,2,6,9,37,42,46,73,85] .e) [0,2,6,9,37,42,46,73,97] .e)))) [0,2,6,9,37,42,46,85,97] (.n (.n (.n (.n (.n .e [0,2,6,9,37,42,46,97] .e) [0,2,6,10,13,21,37,51,61] (.n .e [0,2,6,10,13,37,42,46,85] .e)) [0,2,6,10,21,37,42,46,73] (.n (.n .e [0,2,6,10,29,37,42,46,51] .e) [0,2,6,13,17,21,37,51,61] .e)) [0,2,6,13,17,37,42,46,85] (.n (.n (.n .e [0,2,6,13,21,25,37,51,61] .e) [0,2,6,13,21,37,42,46,68] .e) [0,2,6,13,21,37,42,46,79] (.n (.n .e [0,2,6,13,21,37,42,46,91] .e) [0,2,6,13,21,37,42,47,67] .e))) [0,2,6,13,21,37,42,48,67] (.n (.n (.n (.n .e [0,2,6,13,21,37,42,61,67] .e) [0,2,6,13,21,37,43,46,67] .e) [0,2,6,13,21,37,44,46,67] (.n (.n .e [0,2,6,13,21,37,46,61,67] .e) [0,2,6,13,21,37,51,61,67] .e)) [0,2,6,13,21,37,61,67] (.n (.n (.n .e [0,2,6,13,21,38,42,46,67] .e) [0,2,6,13,22,37,42,46,67] .e) [0,2,6,13,25,37,42,46,53] (.n (.n .e [0,2,6,13,25,37,42,46,57] .e) [0,2,6,13,25,37,42,46,67] .e)))))
set_option maxHeartbeats 0 in
private theorem cT8_5 : T8_5.states.all P8 = true := by decide +kernel
def T8_3 : ST := .n T8_4 [0,2,6,9,21,37,61,73] T8_5
set_option maxHeartbeats 0 in
private theorem cT8_3 : T8_3.states.all P8 = true := by
  unfold T8_3; rw [all_n, cT8_4, cT8_5] <;> decide +kernel
def T8_7 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,13,25,37,42,46,85] .e) [0,2,6,13,25,37,42,46,91] (.n .e [0,2,6,13,25,37,42,46,109] .e)) [0,2,6,13,25,37,42,47,51] (.n (.n .e [0,2,6,13,25,37,42,48,51] .e) [0,2,6,13,25,37,42,51,61] .e)) [0,2,6,13,25,37,43,46,51] (.n (.n (.n .e [0,2,6,13,25,37,44,46,51] .e) [0,2,6,13,25,37,46,51,61] .e) [0,2,6,13,25,37,51,61] (.n (.n .e [0,2,6,13,25,38,42,46,51] .e) [0,2,6,13,25,40,42,46,51] .e))) [0,2,6,13,26,37,42,46,51] (.n (.n (.n (.n .e [0,2,6,13,29,37,42,46,67] .e) [0,2,6,13,33,37,42,46,51] (.n .e [0,2,6,13,37,42,46,51,91] .e)) [0,2,6,13,37,42,46,67,85] (.n (.n .e [0,2,6,13,37,42,46,67,91] .e) [0,2,6,13,37,42,46,85,91] .e)) [0,2,6,13,37,42,46,91] (.n (.n (.n .e [0,2,6,14,21,37,42,46,67] .e) [0,2,6,14,25,37,42,46,51] .e) [0,2,6,17,21,37,42,46,53] (.n (.n .e [0,2,6,17,21,37,42,46,57] .e) [0,2,6,17,21,37,42,46,67] .e)))) [0,2,6,17,21,37,42,46,73] (.n (.n (.n (.n (.n .e [0,2,6,17,21,37,42,46,79] .e) [0,2,6,17,21,37,42,46,85] (.n .e [0,2,6,17,21,37,42,46,109] .e)) [0,2,6,17,21,37,42,47,51] (.n (.n .e [0,2,6,17,21,37,42,48,51] .e) [0,2,6,17,21,37,42,51,61] .e)) [0,2,6,17,21,37,43,46,51] (.n (.n (.n .e [0,2,6,17,21,37,44,46,51] .e) [0,2,6,17,21,37,46,51,61] .e) [0,2,6,17,21,37,51,61] (.n (.n .e [0,2,6,17,21,38,42,46,51] .e) [0,2,6,17,21,40,42,46,51] .e))) [0,2,6,17,22,37,42,46,51] (.n (.n (.n (.n .e [0,2,6,17,25,37,42,46,51] .e) [0,2,6,17,29,37,42,46,51] .e) [0,2,6,17,33,37,42,46,51] (.n (.n .e [0,2,6,17,37,42,46,51,85] .e) [0,2,6,17,37,42,46,85] .e)) [0,2,6,18,21,37,42,46,51] (.n (.n (.n .e [0,2,6,21,25,37,42,46,73] .e) [0,2,6,21,29,37,42,46,67] .e) [0,2,6,21,33,37,42,46,51] (.n (.n .e [0,2,6,21,37,42,46,51,79] .e) [0,2,6,21,37,42,46,67,73] .e)))))
set_option maxHeartbeats 0 in
private theorem cT8_7 : T8_7.states.all P8 = true := by decide +kernel
def T8_8 : ST := (.n (.n (.n (.n (.n (.n .e [0,2,6,21,37,42,46,73,79] .e) [0,2,6,21,37,42,46,79] (.n .e [0,2,6,25,29,37,42,46,51] .e)) [0,2,6,25,33,37,42,46,51] (.n (.n .e [0,2,6,25,37,42,46,51,73] .e) [0,2,6,25,37,42,46,73] .e)) [0,2,6,29,33,37,42,46,51] (.n (.n (.n .e [0,2,6,29,37,42,46,51,67] .e) [0,2,6,29,37,42,46,67] .e) [0,2,6,33,37,42,46,51] (.n (.n .e [0,2,8,9,13,21,37,51,61] .e) [0,2,8,9,13,37,42,46,85] .e))) [0,2,8,9,21,37,42,46,73] (.n (.n (.n (.n .e [0,2,8,9,29,37,42,46,51] .e) [0,2,8,13,21,37,42,46,67] .e) [0,2,8,13,25,37,42,46,51] (.n (.n .e [0,2,8,17,21,37,42,46,51] .e) [0,2,9,13,21,37,42,48,53] .e)) [0,2,9,13,21,37,42,48,57] (.n (.n (.n .e [0,2,9,13,21,37,42,48,67] .e) [0,2,9,13,21,37,42,48,73] .e) [0,2,9,13,21,37,42,48,85] (.n (.n .e [0,2,9,13,21,37,42,48,109] .e) [0,2,9,13,21,37,42,49,51] .e)))) [0,2,9,13,21,37,42,51,64] (.n (.n (.n (.n (.n .e [0,2,9,13,21,37,43,48,51] .e) [0,2,9,13,21,37,44,46,53] (.n .e [0,2,9,13,21,37,44,46,57] .e)) [0,2,9,13,21,37,44,46,67] (.n (.n .e [0,2,9,13,21,37,44,46,73] .e) [0,2,9,13,21,37,44,46,85] .e)) [0,2,9,13,21,37,44,46,109] (.n (.n (.n .e [0,2,9,13,21,37,44,47,51] .e) [0,2,9,13,21,37,44,48,51] .e) [0,2,9,13,21,37,44,51,61] (.n (.n .e [0,2,9,13,21,37,44,51,64] .e) [0,2,9,13,21,37,45,46,51] .e))) [0,2,9,13,21,37,46,51,64] (.n (.n (.n (.n .e [0,2,9,13,21,37,48,51,61] .e) [0,2,9,13,21,37,48,51,64] .e) [0,2,9,13,21,37,51,61,64] (.n (.n .e [0,2,9,13,21,37,51,64] .e) [0,2,9,13,21,38,42,48,51] .e)) [0,2,9,13,21,38,44,46,51] (.n (.n (.n .e [0,2,9,13,21,40,42,48,51] .e) [0,2,9,13,21,40,44,46,51] .e) [0,2,9,13,22,37,42,48,51] (.n (.n .e [0,2,9,13,22,37,44,46,51] .e) [0,2,9,13,25,37,42,48,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT8_8 : T8_8.states.all P8 = true := by decide +kernel
def T8_6 : ST := .n T8_7 [0,2,6,21,37,42,46,67,79] T8_8
set_option maxHeartbeats 0 in
private theorem cT8_6 : T8_6.states.all P8 = true := by
  unfold T8_6; rw [all_n, cT8_7, cT8_8] <;> decide +kernel
def T8_2 : ST := .n T8_3 [0,2,6,13,25,37,42,46,73] T8_6
set_option maxHeartbeats 0 in
private theorem cT8_2 : T8_2.states.all P8 = true := by
  unfold T8_2; rw [all_n, cT8_3, cT8_6] <;> decide +kernel
def T8_12 : ST := (.n (.n (.n (.n (.n .e [0,2,9,13,29,37,42,48,51] .e) [0,2,9,13,29,37,44,46,51] (.n .e [0,2,9,13,37,42,44,46,85] .e)) [0,2,9,13,37,42,46,48,85] (.n (.n .e [0,2,9,13,37,42,48,51,85] .e) [0,2,9,13,37,42,48,85] .e)) [0,2,9,13,37,44,46,51,85] (.n (.n (.n .e [0,2,9,13,37,44,46,85] .e) [0,2,9,14,21,37,42,48,51] .e) [0,2,9,14,21,37,44,46,51] (.n (.n .e [0,2,9,17,21,37,42,48,51] .e) [0,2,9,17,21,37,44,46,51] .e))) [0,2,9,21,29,37,42,48,51] (.n (.n (.n (.n .e [0,2,9,21,29,37,44,46,51] .e) [0,2,9,21,37,42,44,46,73] (.n .e [0,2,9,21,37,42,46,48,73] .e)) [0,2,9,21,37,42,48,51,73] (.n (.n .e [0,2,9,21,37,42,48,73] .e) [0,2,9,21,37,44,46,51,73] .e)) [0,2,9,21,37,44,46,73] (.n (.n (.n .e [0,2,9,29,37,42,44,46,51] .e) [0,2,9,29,37,42,46,48,51] .e) [0,2,9,29,37,42,48,51] (.n (.n .e [0,2,9,29,37,44,46,51] .e) [0,2,10,13,21,37,42,48,51] .e))))
set_option maxHeartbeats 0 in
private theorem cT8_12 : T8_12.states.all P8 = true := by decide +kernel
def T8_13 : ST := (.n (.n (.n (.n (.n .e [0,2,13,17,21,37,42,48,51] .e) [0,2,13,17,21,37,44,46,51] (.n .e [0,2,13,21,25,37,42,48,51] .e)) [0,2,13,21,25,37,44,46,51] (.n (.n .e [0,2,13,21,37,42,44,46,67] .e) [0,2,13,21,37,42,46,48,67] .e)) [0,2,13,21,37,42,48,51,67] (.n (.n (.n .e [0,2,13,21,37,42,48,67] .e) [0,2,13,21,37,44,46,51,67] .e) [0,2,13,21,37,44,46,67] (.n (.n .e [0,2,13,25,37,42,44,46,51] .e) [0,2,13,25,37,42,46,48,51] .e))) [0,2,13,25,37,42,48,51] (.n (.n (.n (.n .e [0,2,13,25,37,44,46,51] .e) [0,2,17,21,37,42,44,46,51] .e) [0,2,17,21,37,42,46,48,51] (.n (.n .e [0,2,17,21,37,42,48,51] .e) [0,2,17,21,37,44,46,51] .e)) [0,4,6,9,13,21,37,51,61] (.n (.n (.n .e [0,4,6,9,13,37,42,46,85] .e) [0,4,6,9,21,37,42,46,73] .e) [0,4,6,9,29,37,42,46,51] (.n (.n .e [0,4,6,13,21,37,42,46,67] .e) [0,4,6,13,25,37,42,46,51] .e))))
set_option maxHeartbeats 0 in
private theorem cT8_13 : T8_13.states.all P8 = true := by decide +kernel
def T8_11 : ST := .n T8_12 [0,2,10,13,21,37,44,46,51] T8_13
set_option maxHeartbeats 0 in
private theorem cT8_11 : T8_11.states.all P8 = true := by
  unfold T8_11; rw [all_n, cT8_12, cT8_13] <;> decide +kernel
def T8_14 : ST := (.n (.n (.n (.n (.n (.n .e [0,4,9,13,21,37,42,48,51] .e) [0,4,9,13,21,37,44,46,51] (.n .e [0,6,9,12,13,21,37,51,61] .e)) [0,6,9,12,13,37,42,46,85] (.n (.n .e [0,6,9,12,21,37,42,46,73] .e) [0,6,9,12,29,37,42,46,51] .e)) [0,6,9,13,16,21,37,51,61] (.n (.n (.n .e [0,6,9,13,16,37,42,46,85] .e) [0,6,9,13,21,24,37,51,61] .e) [0,6,9,13,21,37,40,51,61] (.n (.n .e [0,6,9,13,21,37,42,46,55] .e) [0,6,9,13,21,37,42,46,59] .e))) [0,6,9,13,21,37,42,46,71] (.n (.n (.n (.n .e [0,6,9,13,21,37,42,46,77] .e) [0,6,9,13,21,37,42,46,89] .e) [0,6,9,13,21,37,42,46,112] (.n (.n .e [0,6,9,13,21,37,42,47,57] .e) [0,6,9,13,21,37,42,48,57] .e)) [0,6,9,13,21,37,42,57,61] (.n (.n (.n .e [0,6,9,13,21,37,43,46,57] .e) [0,6,9,13,21,37,44,46,57] .e) [0,6,9,13,21,37,46,57,61] (.n (.n .e [0,6,9,13,21,37,51,57,61] .e) [0,6,9,13,21,37,57,61] .e)))) [0,6,9,13,21,38,42,46,57] (.n (.n (.n (.n (.n .e [0,6,9,13,21,39,42,46,51] .e) [0,6,9,13,21,40,42,46,53] (.n .e [0,6,9,13,21,40,42,46,57] .e)) [0,6,9,13,21,40,42,46,67] (.n (.n .e [0,6,9,13,21,40,42,46,73] .e) [0,6,9,13,21,40,42,46,85] .e)) [0,6,9,13,21,40,42,46,109] (.n (.n (.n .e [0,6,9,13,21,40,42,46,112] .e) [0,6,9,13,21,40,42,47,51] .e) [0,6,9,13,21,40,42,48,51] (.n (.n .e [0,6,9,13,21,40,42,51,61] .e) [0,6,9,13,21,40,43,46,51] .e))) [0,6,9,13,21,40,44,46,51] (.n (.n (.n (.n .e [0,6,9,13,21,40,46,51,61] .e) [0,6,9,13,21,40,51,61] .e) [0,6,9,13,21,41,42,46,51] (.n (.n .e [0,6,9,13,22,37,42,46,57] .e) [0,6,9,13,22,40,42,46,51] .e)) [0,6,9,13,23,37,42,46,51] (.n (.n (.n .e [0,6,9,13,24,37,42,46,85] .e) [0,6,9,13,25,37,42,46,57] .e) [0,6,9,13,25,40,42,46,51] (.n (.n .e [0,6,9,13,29,37,42,46,57] .e) [0,6,9,13,29,40,42,46,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT8_14 : T8_14.states.all P8 = true := by decide +kernel
def T8_10 : ST := .n T8_11 [0,4,6,17,21,37,42,46,51] T8_14
set_option maxHeartbeats 0 in
private theorem cT8_10 : T8_10.states.all P8 = true := by
  unfold T8_10; rw [all_n, cT8_11, cT8_14] <;> decide +kernel
def T8_16 : ST := (.n (.n (.n (.n (.n (.n .e [0,6,9,13,37,42,46,57,85] .e) [0,6,9,13,37,42,46,85,89] (.n .e [0,6,9,14,21,37,42,46,57] .e)) [0,6,9,14,21,40,42,46,51] (.n (.n .e [0,6,9,15,21,37,42,46,51] .e) [0,6,9,16,21,37,42,46,73] .e)) [0,6,9,16,29,37,42,46,51] (.n (.n (.n .e [0,6,9,17,21,37,42,46,57] .e) [0,6,9,17,21,40,42,46,51] .e) [0,6,9,21,24,37,42,46,73] (.n (.n .e [0,6,9,21,29,37,42,46,57] .e) [0,6,9,21,29,40,42,46,51] .e))) [0,6,9,21,37,40,42,46,73] (.n (.n (.n (.n .e [0,6,9,21,37,42,46,57,73] .e) [0,6,9,21,37,42,46,73,77] (.n .e [0,6,9,24,29,37,42,46,51] .e)) [0,6,9,29,32,37,42,46,51] (.n (.n .e [0,6,9,29,37,40,42,46,51] .e) [0,6,9,29,37,42,46,51,57] .e)) [0,6,9,29,37,42,46,57] (.n (.n (.n .e [0,6,9,29,40,42,46,51] .e) [0,6,10,13,21,37,42,46,57] .e) [0,6,10,13,21,40,42,46,51] (.n (.n .e [0,6,11,13,21,37,42,46,51] .e) [0,6,12,13,21,37,42,46,67] .e)))) [0,6,12,13,25,37,42,46,51] (.n (.n (.n (.n (.n .e [0,6,12,17,21,37,42,46,51] .e) [0,6,13,16,21,37,42,46,67] (.n .e [0,6,13,16,25,37,42,46,51] .e)) [0,6,13,17,21,37,42,46,57] (.n (.n .e [0,6,13,17,21,40,42,46,51] .e) [0,6,13,21,24,37,42,46,67] .e)) [0,6,13,21,25,37,42,46,57] (.n (.n (.n .e [0,6,13,21,25,40,42,46,51] .e) [0,6,13,21,37,40,42,46,67] .e) [0,6,13,21,37,42,46,57,67] (.n (.n .e [0,6,13,21,37,42,46,67,71] .e) [0,6,13,24,25,37,42,46,51] .e))) [0,6,13,25,28,37,42,46,51] (.n (.n (.n (.n .e [0,6,13,25,37,40,42,46,51] .e) [0,6,13,25,37,42,46,51,57] .e) [0,6,13,25,37,42,46,57] (.n (.n .e [0,6,13,25,40,42,46,51] .e) [0,6,16,17,21,37,42,46,51] .e)) [0,6,17,20,21,37,42,46,51] (.n (.n (.n .e [0,6,17,21,24,37,42,46,51] .e) [0,6,17,21,37,40,42,46,51] .e) [0,6,17,21,37,42,46,51,57] (.n (.n .e [0,6,17,21,37,42,46,57] .e) [0,6,17,21,40,42,46,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT8_16 : T8_16.states.all P8 = true := by decide +kernel
def T8_17 : ST := (.n (.n (.n (.n (.n (.n .e [0,8,9,13,21,40,42,46,51] .e) [0,9,12,13,21,37,42,48,51] (.n .e [0,9,12,13,21,37,44,46,51] .e)) [0,9,13,16,21,37,42,48,51] (.n (.n .e [0,9,13,16,21,37,44,46,51] .e) [0,9,13,21,24,37,42,48,51] .e)) [0,9,13,21,24,37,44,46,51] (.n (.n (.n .e [0,9,13,21,37,40,42,48,51] .e) [0,9,13,21,37,40,44,46,51] .e) [0,9,13,21,37,42,44,46,57] (.n (.n .e [0,9,13,21,37,42,46,48,57] .e) [0,9,13,21,37,42,48,51,57] .e))) [0,9,13,21,37,42,48,57] (.n (.n (.n (.n .e [0,9,13,21,37,44,46,51,57] .e) [0,9,13,21,37,44,46,57] .e) [0,9,13,21,40,42,44,46,51] (.n (.n .e [0,9,13,21,40,42,46,48,51] .e) [0,9,13,21,40,42,48,51] .e)) [0,9,13,21,40,44,46,51] (.n (.n (.n .e [2,6,9,13,21,37,42,47,53] .e) [2,6,9,13,21,37,43,46,53] .e) [2,6,9,13,21,37,43,47,51] (.n (.n .e [2,6,9,13,21,38,42,46,53] .e) [2,6,9,13,21,38,42,47,51] .e)))) [2,6,9,13,21,38,43,46,51] (.n (.n (.n (.n (.n .e [2,6,9,13,22,37,42,47,51] .e) [2,6,9,13,22,37,43,46,51] (.n .e [2,6,9,13,22,38,42,46,51] .e)) [2,6,9,14,21,37,42,47,51] (.n (.n .e [2,6,9,14,21,37,43,46,51] .e) [2,6,9,14,21,38,42,46,51] .e)) [2,6,9,14,22,37,42,46,51] (.n (.n (.n .e [2,6,10,13,21,37,42,47,51] .e) [2,6,10,13,21,37,43,46,51] .e) [2,6,10,13,21,38,42,46,51] (.n (.n .e [2,6,10,13,22,37,42,46,51] .e) [2,6,10,14,21,37,42,46,51] .e))) [2,8,9,13,21,37,42,46,53] (.n (.n (.n (.n .e [2,8,9,13,21,38,42,46,51] .e) [2,8,9,13,22,37,42,46,51] .e) [2,8,9,14,21,37,42,46,51] (.n (.n .e [2,8,10,13,21,37,42,46,51] .e) [3,6,9,13,21,37,42,46,51] .e)) [4,6,9,13,21,37,42,47,51] (.n (.n (.n .e [4,6,9,13,21,37,43,46,51] .e) [4,6,9,13,22,37,42,46,51] .e) [4,6,9,14,21,37,42,46,51] (.n (.n .e [4,6,10,13,21,37,42,46,51] .e) [4,8,9,13,21,37,42,46,51] .e)))))
set_option maxHeartbeats 0 in
private theorem cT8_17 : T8_17.states.all P8 = true := by decide +kernel
def T8_15 : ST := .n T8_16 [0,8,9,13,21,37,42,46,57] T8_17
set_option maxHeartbeats 0 in
private theorem cT8_15 : T8_15.states.all P8 = true := by
  unfold T8_15; rw [all_n, cT8_16, cT8_17] <;> decide +kernel
def T8_9 : ST := .n T8_10 [0,6,9,13,37,40,42,46,85] T8_15
set_option maxHeartbeats 0 in
private theorem cT8_9 : T8_9.states.all P8 = true := by
  unfold T8_9; rw [all_n, cT8_10, cT8_15] <;> decide +kernel
def T8_1 : ST := .n T8_2 [0,2,9,13,25,37,44,46,51] T8_9
set_option maxHeartbeats 0 in
private theorem cT8_1 : T8_1.states.all P8 = true := by
  unfold T8_1; rw [all_n, cT8_2, cT8_9] <;> decide +kernel
def T8 : ST := T8_1
private theorem imp8 : ∀ c ∈ T8.states, Impossible 8 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 7) (o := O7) (ho_tab imp7) (List.all_eq_true.mp cT8_1 c hc)
-- budget 9: 47 live sets
def O8 : List Sig → Bool := fun w => !known T8 w
def P9 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 8 0 (c.map dec) O8 O8)
def T9_2 : ST := (.n (.n (.n (.n (.n .e [0,1,6,9,13,21,37,42,46,51] .e) [0,2,6,9,13,21,37,42,46,53] .e) [0,2,6,9,13,21,37,42,46,57] (.n (.n .e [0,2,6,9,13,21,37,42,46,67] .e) [0,2,6,9,13,21,37,42,46,73] .e)) [0,2,6,9,13,21,37,42,46,85] (.n (.n (.n .e [0,2,6,9,13,21,37,42,46,109] .e) [0,2,6,9,13,21,37,42,47,51] .e) [0,2,6,9,13,21,37,42,48,51] (.n (.n .e [0,2,6,9,13,21,37,42,51,61] .e) [0,2,6,9,13,21,37,43,46,51] .e))) [0,2,6,9,13,21,37,44,46,51] (.n (.n (.n (.n .e [0,2,6,9,13,21,37,46,51,61] .e) [0,2,6,9,13,21,37,51,61] .e) [0,2,6,9,13,21,38,42,46,51] (.n (.n .e [0,2,6,9,13,21,40,42,46,51] .e) [0,2,6,9,13,22,37,42,46,51] .e)) [0,2,6,9,13,25,37,42,46,51] (.n (.n (.n .e [0,2,6,9,13,29,37,42,46,51] .e) [0,2,6,9,13,37,42,46,51,85] .e) [0,2,6,9,13,37,42,46,85] (.n (.n .e [0,2,6,9,14,21,37,42,46,51] .e) [0,2,6,9,17,21,37,42,46,51] .e))))
set_option maxHeartbeats 0 in
private theorem cT9_2 : T9_2.states.all P9 = true := by decide +kernel
def T9_3 : ST := (.n (.n (.n (.n (.n .e [0,2,6,9,21,37,42,46,51,73] .e) [0,2,6,9,21,37,42,46,73] .e) [0,2,6,9,29,37,42,46,51] (.n (.n .e [0,2,6,10,13,21,37,42,46,51] .e) [0,2,6,13,17,21,37,42,46,51] .e)) [0,2,6,13,21,25,37,42,46,51] (.n (.n (.n .e [0,2,6,13,21,37,42,46,51,67] .e) [0,2,6,13,21,37,42,46,67] .e) [0,2,6,13,25,37,42,46,51] (.n (.n .e [0,2,6,17,21,37,42,46,51] .e) [0,2,8,9,13,21,37,42,46,51] .e))) [0,2,9,13,21,37,42,44,46,51] (.n (.n (.n (.n .e [0,2,9,13,21,37,42,46,48,51] .e) [0,2,9,13,21,37,42,48,51] .e) [0,2,9,13,21,37,44,46,51] (.n (.n .e [0,4,6,9,13,21,37,42,46,51] .e) [0,6,9,12,13,21,37,42,46,51] .e)) [0,6,9,13,16,21,37,42,46,51] (.n (.n (.n .e [0,6,9,13,21,24,37,42,46,51] .e) [0,6,9,13,21,37,40,42,46,51] .e) [0,6,9,13,21,37,42,46,51,57] (.n (.n .e [0,6,9,13,21,37,42,46,57] .e) [0,6,9,13,21,40,42,46,51] .e))))
set_option maxHeartbeats 0 in
private theorem cT9_3 : T9_3.states.all P9 = true := by decide +kernel
def T9_1 : ST := .n T9_2 [0,2,6,9,21,29,37,42,46,51] T9_3
set_option maxHeartbeats 0 in
private theorem cT9_1 : T9_1.states.all P9 = true := by
  unfold T9_1; rw [all_n, cT9_2, cT9_3] <;> decide +kernel
def T9 : ST := T9_1
private theorem imp9 : ∀ c ∈ T9.states, Impossible 9 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 8) (o := O8) (ho_tab imp8) (List.all_eq_true.mp cT9_1 c hc)
-- budget 10: 1 live sets
def O9 : List Sig → Bool := fun w => !known T9 w
def P10 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 9 0 (c.map dec) O9 O9)
def T10_1 : ST := (.n .e [0,2,6,9,13,21,37,42,46,51] .e)
set_option maxHeartbeats 0 in
private theorem cT10_1 : T10_1.states.all P10 = true := by decide +kernel
def T10 : ST := T10_1
private theorem imp10 : ∀ c ∈ T10.states, Impossible 10 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 9) (o := O9) (ho_tab imp9) (List.all_eq_true.mp cT10_1 c hc)
set_option maxHeartbeats 0 in
-- every sublist of the inputs either misses a (positive, negative) pair or is a stored set of budget 10
private theorem checked : raw.sublists.all
    (fun l => unionSep false l != top || known T10 l) = true := by decide +kernel
theorem lower : ¬ PEqualNP.Represents.RepSizeAtMost table 10 := by
  rintro ⟨C,mono,hs,he⟩
  obtain ⟨k,S,hk,live,sub⟩ := extract C.gates raw mono
    (circuit_target C (by
      intro g hg
      obtain ⟨op, len⟩ := mono g hg
      exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (op.elim Or.inl (fun x => Or.inr (Or.inl x)) : g.op = .and ∨ g.op = .or ∨ g.op = .not),len⟩) he)
  have hl : raw.filter (fun a => decide (a ∈ S)) ∈ raw.sublists :=
    List.mem_sublists.mpr List.filter_sublist
  have hn : (raw.filter (fun a => decide (a ∈ S))).Nodup := raw_nd.filter _
  have hS : (raw.filter (fun a => decide (a ∈ S))).toFinset = S := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨sub a h, h⟩⟩
  have cv : unionSep false (raw.filter (fun a => decide (a ∈ S))) = top := live_cover live hS
  have hc := List.all_eq_true.mp checked _ hl
  simp only [cv, bne_self_eq_false, Bool.false_or] at hc
  obtain ⟨c, hcm, hce⟩ := known_sound hc
  exact imp10 c hcm k (hk.trans hs) (by rw [hce, hS]; exact restrict_live live)

end PEqualNP.Outside.L_meta_60473.Lower

theorem PEqualNP.Outside.L_meta_60473 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (917311 : ℕ).testBit (6 * u.val + v.val)) 10) :=
  PEqualNP.Outside.L_meta_60473.Lower.lower
-- twins_sig store format 1
