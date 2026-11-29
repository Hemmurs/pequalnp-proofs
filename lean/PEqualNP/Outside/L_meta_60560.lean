import Mathlib
import PEqualNP.Defs
-- Signature search of merged L_meta_5551 (live-wire extraction and coverage search adapted there from
-- merged L_meta_1007), generalised to the 4 x 6 table: 15 positive and 9 negative cells, 135-bit signatures,
-- with a memo table of excluded live sets (twins_sig generator).
-- Live-wire extraction and coverage search adapted from merged L_meta_1007.
namespace PEqualNP.Outside.L_meta_60560.Lower

abbrev B := BitVec 135
abbrev Sig := B × B
def top : B := BitVec.allOnes 135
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
def raw0 : Sig := (BitVec.ofNat 135 0xfffffffff, BitVec.ofNat 135 (hx [0x80c06030180c0603, 0xc06030180c060301]))
def raw1 : Sig := (BitVec.ofNat 135 (hx [0xfffffff000000000, 0xff]), BitVec.ofNat 135 (hx [0x30180c06030180c, 0x180c06030180c06, 0x3]))
def raw2 : Sig := (BitVec.ofNat 135 (hx [0x0, 0xfffffffff00]), BitVec.ofNat 135 (hx [0xc06030180c06030, 0x6030180c0603018, 0xc]))
def raw3 : Sig := (BitVec.ofNat 135 (hx [0x0, 0xfffff00000000000, 0x7f]), BitVec.ofNat 135 (hx [0x70381c0e070381c0, 0x381c0e070381c0e0, 0x70]))
def raw4 : Sig := (BitVec.ofNat 135 (hx [0x1ff0000001ff, 0x1ff0000001ff00]), BitVec.ofNat 135 0x0)
def raw5 : Sig := (BitVec.ofNat 135 (hx [0x3fe0000003fe00, 0x3fe0000003fe0000]), BitVec.ofNat 135 0x0)
def raw6 : Sig := (BitVec.ofNat 135 (hx [0x7fc0000000000000, 0xc0000007fc000000, 0x7f]), BitVec.ofNat 135 (hx [0x8040201008040201, 0x4020100804020100]))
def raw7 : Sig := (BitVec.ofNat 135 (hx [0x8000000000000000, 0xff8000000ff]), BitVec.ofNat 135 (hx [0x1088442211088442, 0x8844221108844221, 0x10]))
def raw8 : Sig := (BitVec.ofNat 135 0x7fc0000, BitVec.ofNat 135 (hx [0x25128944a2512894, 0x128944a25128944a, 0x25]))
def raw9 : Sig := (BitVec.ofNat 135 0xff8000000, BitVec.ofNat 135 (hx [0x4a25128944a25128, 0x25128944a2512894, 0x4a]))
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
  by_cases hi : i < 135
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 135 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 135
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 135 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 135)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 135) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 135 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 135)] <;> simp [hi]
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

def bit (side : Bool) (i : Fin 135) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 135).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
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


def table (u : Fin 4) (v : Fin 6) := (1897459 : Nat).testBit (6*u.val+v.val)
def coords (side : Bool) (i : Fin 135) : Fin 4 × Fin 6 :=
  if side then ([(0,0),(0,1),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2)] : List (Fin 4 × Fin 6)).getD (i.val/9) (0,0)
  else ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,3),(3,4),(3,5)] : List (Fin 4 × Fin 6)).getD (i.val % 9) (0,0)
private theorem sample_ok : ∀ (s : Bool) (i : Fin 135),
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
def ESIG : List Sig := [(BitVec.ofNat 135 0x7fc0000, BitVec.ofNat 135 (hx [0x25128944a2512894, 0x128944a25128944a, 0x25])),
  (BitVec.ofNat 135 0xff8000000, BitVec.ofNat 135 (hx [0x4a25128944a25128, 0x25128944a2512894, 0x4a])),
  (BitVec.ofNat 135 0xffffc0000, BitVec.ofNat 135 0x0),
  (BitVec.ofNat 135 0xffffc0000, BitVec.ofNat 135 (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f])),
  (BitVec.ofNat 135 0xfffffffff, BitVec.ofNat 135 (hx [0x80c06030180c0603, 0xc06030180c060301])),
  (BitVec.ofNat 135 (hx [0xfffffff000000000, 0xff]), BitVec.ofNat 135 (hx [0x30180c06030180c, 0x180c06030180c06, 0x3])),
  (BitVec.ofNat 135 (hx [0xfffffff007fc0000, 0xff]), BitVec.ofNat 135 (hx [0x271389c4e271389c, 0x1389c4e271389c4e, 0x27])),
  (BitVec.ofNat 135 (hx [0xfffffffff8000000, 0xff]), BitVec.ofNat 135 (hx [0x4b2592c964b2592c, 0x2592c964b2592c96, 0x4b])),
  (BitVec.ofNat 135 (hx [0xfffffffffffc0000, 0xff]), BitVec.ofNat 135 (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f])),
  (BitVec.ofNat 135 (hx [0x8000000000000000, 0xff8000000ff]), BitVec.ofNat 135 (hx [0x1088442211088442, 0x8844221108844221, 0x10])),
  (BitVec.ofNat 135 (hx [0x8000000fffffffff, 0xff8000000ff]), BitVec.ofNat 135 (hx [0x90c86432190c8643, 0xc86432190c864321, 0x10])),
  (BitVec.ofNat 135 (hx [0x0, 0xfffffffff00]), BitVec.ofNat 135 (hx [0xc06030180c06030, 0x6030180c0603018, 0xc])),
  (BitVec.ofNat 135 (hx [0x7fc0000, 0xfffffffff00]), BitVec.ofNat 135 (hx [0x2d168b45a2d168b4, 0x168b45a2d168b45a, 0x2d])),
  (BitVec.ofNat 135 (hx [0xff8000000, 0xfffffffff00]), BitVec.ofNat 135 (hx [0x4e271389c4e27138, 0x271389c4e271389c, 0x4e])),
  (BitVec.ofNat 135 (hx [0xffffc0000, 0xfffffffff00]), BitVec.ofNat 135 (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f])),
  (BitVec.ofNat 135 (hx [0xfffffff000000000, 0xfffffffffff]), BitVec.ofNat 135 (hx [0xf0783c1e0f0783c, 0x783c1e0f0783c1e, 0xf])),
  (BitVec.ofNat 135 (hx [0xfffffff007fc0000, 0xfffffffffff]), BitVec.ofNat 135 (hx [0x2f178bc5e2f178bc, 0x178bc5e2f178bc5e, 0x2f])),
  (BitVec.ofNat 135 (hx [0xfffffffff8000000, 0xfffffffffff]), BitVec.ofNat 135 (hx [0x4f2793c9e4f2793c, 0x2793c9e4f2793c9e, 0x4f])),
  (BitVec.ofNat 135 (hx [0xfffffffffffc0000, 0xfffffffffff]), BitVec.ofNat 135 (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f])),
  (BitVec.ofNat 135 (hx [0x1ff0000001ff, 0x1ff0000001ff00]), BitVec.ofNat 135 0x0),
  (BitVec.ofNat 135 (hx [0x1ffffffc01ff, 0x1ff0000001ff00]), BitVec.ofNat 135 0x0),
  (BitVec.ofNat 135 (hx [0x3fe0000003fe00, 0x3fe0000003fe0000]), BitVec.ofNat 135 0x0),
  (BitVec.ofNat 135 (hx [0x3fe00ffffffe00, 0x3fe0000003fe0000]), BitVec.ofNat 135 0x0),
  (BitVec.ofNat 135 (hx [0x3ffff00003ffff, 0x3ffff00003ffff00]), BitVec.ofNat 135 0x0),
  (BitVec.ofNat 135 (hx [0x3fffffffffffff, 0x3ffff00003ffff00]), BitVec.ofNat 135 0x0),
  (BitVec.ofNat 135 (hx [0x7fc0000000000000, 0xc0000007fc000000, 0x7f]), BitVec.ofNat 135 (hx [0x8040201008040201, 0x4020100804020100])),
  (BitVec.ofNat 135 (hx [0x7fc0000fffffffff, 0xc0000007fc000000, 0x7f]), BitVec.ofNat 135 (hx [0x80c06030180c0603, 0xc06030180c060301])),
  (BitVec.ofNat 135 (hx [0x0, 0xfffff00000000000, 0x7f]), BitVec.ofNat 135 (hx [0x70381c0e070381c0, 0x381c0e070381c0e0, 0x70])),
  (BitVec.ofNat 135 (hx [0x7fc0000, 0xfffff00000000000, 0x7f]), BitVec.ofNat 135 (hx [0x753a9d4ea753a9d4, 0x3a9d4ea753a9d4ea, 0x75])),
  (BitVec.ofNat 135 (hx [0xff8000000, 0xfffff00000000000, 0x7f]), BitVec.ofNat 135 (hx [0x7a3d1e8f47a3d1e8, 0x3d1e8f47a3d1e8f4, 0x7a])),
  (BitVec.ofNat 135 (hx [0xffffc0000, 0xfffff00000000000, 0x7f]), BitVec.ofNat 135 (hx [0x7f3f9fcfe7f3f9fc, 0x3f9fcfe7f3f9fcfe, 0x7f])),
  (BitVec.ofNat 135 (hx [0x8000000000000000, 0xfffffff8000000ff, 0x7f]), BitVec.ofNat 135 (hx [0x70b85c2e170b85c2, 0xb85c2e170b85c2e1, 0x70]))]
def dec (i : Nat) : Sig := ESIG.getD i zero
def BAD : Nat := 32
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
def SIT : IT := (.n (.n (.n (.n (.n (.n .e 0x7fc0000 (hx [0x25128944a2512894, 0x128944a25128944a, 0x25]) 0 .e) 0xff8000000 (hx [0x4a25128944a25128, 0x25128944a2512894, 0x4a]) 1 .e) 0xffffc0000 0x0 2 (.n .e 0xffffc0000 (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f]) 3 .e)) 0xfffffffff (hx [0x80c06030180c0603, 0xc06030180c060301]) 4 (.n (.n .e (hx [0xfffffff000000000, 0xff]) (hx [0x30180c06030180c, 0x180c06030180c06, 0x3]) 5 .e) (hx [0xfffffff007fc0000, 0xff]) (hx [0x271389c4e271389c, 0x1389c4e271389c4e, 0x27]) 6 (.n .e (hx [0xfffffffff8000000, 0xff]) (hx [0x4b2592c964b2592c, 0x2592c964b2592c96, 0x4b]) 7 .e))) (hx [0xfffffffffffc0000, 0xff]) (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f]) 8 (.n (.n (.n .e (hx [0x8000000000000000, 0xff8000000ff]) (hx [0x1088442211088442, 0x8844221108844221, 0x10]) 9 .e) (hx [0x8000000fffffffff, 0xff8000000ff]) (hx [0x90c86432190c8643, 0xc86432190c864321, 0x10]) 10 (.n .e (hx [0x0, 0xfffffffff00]) (hx [0xc06030180c06030, 0x6030180c0603018, 0xc]) 11 .e)) (hx [0x7fc0000, 0xfffffffff00]) (hx [0x2d168b45a2d168b4, 0x168b45a2d168b45a, 0x2d]) 12 (.n (.n .e (hx [0xff8000000, 0xfffffffff00]) (hx [0x4e271389c4e27138, 0x271389c4e271389c, 0x4e]) 13 .e) (hx [0xffffc0000, 0xfffffffff00]) (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f]) 14 (.n .e (hx [0xfffffff000000000, 0xfffffffffff]) (hx [0xf0783c1e0f0783c, 0x783c1e0f0783c1e, 0xf]) 15 .e)))) (hx [0xfffffff007fc0000, 0xfffffffffff]) (hx [0x2f178bc5e2f178bc, 0x178bc5e2f178bc5e, 0x2f]) 16 (.n (.n (.n (.n .e (hx [0xfffffffff8000000, 0xfffffffffff]) (hx [0x4f2793c9e4f2793c, 0x2793c9e4f2793c9e, 0x4f]) 17 .e) (hx [0xfffffffffffc0000, 0xfffffffffff]) (hx [0x6f379bcde6f379bc, 0x379bcde6f379bcde, 0x6f]) 18 (.n .e (hx [0x1ff0000001ff, 0x1ff0000001ff00]) 0x0 19 .e)) (hx [0x1ffffffc01ff, 0x1ff0000001ff00]) 0x0 20 (.n (.n .e (hx [0x3fe0000003fe00, 0x3fe0000003fe0000]) 0x0 21 .e) (hx [0x3fe00ffffffe00, 0x3fe0000003fe0000]) 0x0 22 (.n .e (hx [0x3ffff00003ffff, 0x3ffff00003ffff00]) 0x0 23 .e))) (hx [0x3fffffffffffff, 0x3ffff00003ffff00]) 0x0 24 (.n (.n (.n .e (hx [0x7fc0000000000000, 0xc0000007fc000000, 0x7f]) (hx [0x8040201008040201, 0x4020100804020100]) 25 .e) (hx [0x7fc0000fffffffff, 0xc0000007fc000000, 0x7f]) (hx [0x80c06030180c0603, 0xc06030180c060301]) 26 (.n .e (hx [0x0, 0xfffff00000000000, 0x7f]) (hx [0x70381c0e070381c0, 0x381c0e070381c0e0, 0x70]) 27 .e)) (hx [0x7fc0000, 0xfffff00000000000, 0x7f]) (hx [0x753a9d4ea753a9d4, 0x3a9d4ea753a9d4ea, 0x75]) 28 (.n (.n .e (hx [0xff8000000, 0xfffff00000000000, 0x7f]) (hx [0x7a3d1e8f47a3d1e8, 0x3d1e8f47a3d1e8f4, 0x7a]) 29 .e) (hx [0xffffc0000, 0xfffff00000000000, 0x7f]) (hx [0x7f3f9fcfe7f3f9fc, 0x3f9fcfe7f3f9fcfe, 0x7f]) 30 (.n .e (hx [0x8000000000000000, 0xfffffff8000000ff, 0x7f]) (hx [0x70b85c2e170b85c2, 0xb85c2e170b85c2e1, 0x70]) 31 .e)))))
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

-- budget 3: 1 live sets
def O2 : List Sig → Bool := search 2 0
def P3 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 2 0 (c.map dec) O2 O2)
def T3_1 : ST := (.n .e [15,24,25,31] .e)
set_option maxHeartbeats 0 in
private theorem cT3_1 : T3_1.states.all P3 = true := by decide +kernel
def T3 : ST := T3_1
private theorem imp3 : ∀ c ∈ T3.states, Impossible 3 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 2) (o := O2) (ho_search 2) (List.all_eq_true.mp cT3_1 c hc)
-- budget 4: 10 live sets
def O3 : List Sig → Bool := fun w => !known T3 w
def P4 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 3 0 (c.map dec) O3 O3)
def T4_1 : ST := (.n (.n (.n (.n .e [2,15,23,25,31] .e) [5,11,24,25,31] .e) [9,15,23,26,30] (.n (.n .e [9,15,24,25,27] .e) [9,16,23,26,29] .e)) [9,17,23,26,28] (.n (.n (.n .e [9,18,23,26,27] .e) [10,18,23,25,27] .e) [15,19,22,25,31] (.n .e [15,20,21,25,31] .e)))
set_option maxHeartbeats 0 in
private theorem cT4_1 : T4_1.states.all P4 = true := by decide +kernel
def T4 : ST := T4_1
private theorem imp4 : ∀ c ∈ T4.states, Impossible 4 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 3) (o := O3) (ho_tab imp3) (List.all_eq_true.mp cT4_1 c hc)
-- budget 5: 39 live sets
def O4 : List Sig → Bool := fun w => !known T4 w
def P5 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 4 0 (c.map dec) O4 O4)
def T5_1 : ST := (.n (.n (.n (.n (.n (.n .e [0,9,15,23,26,29] .e) [0,9,17,23,26,27] .e) [0,10,17,23,25,27] (.n .e [1,9,15,23,26,28] .e)) [1,9,16,23,26,27] (.n (.n (.n .e [1,10,16,23,25,27] .e) [2,5,11,23,25,31] .e) [2,9,15,23,25,27] (.n .e [2,15,19,21,25,31] .e))) [3,4,15,23,25,31] (.n (.n (.n (.n .e [3,9,15,23,26,27] .e) [3,10,15,23,25,27] .e) [4,9,15,23,25,30] (.n .e [4,9,16,23,25,29] .e)) [4,9,17,23,25,28] (.n (.n (.n .e [4,9,18,23,25,27] .e) [5,9,11,23,26,30] .e) [5,9,11,24,25,27] (.n .e [5,9,12,23,26,29] .e)))) [5,9,13,23,26,28] (.n (.n (.n (.n (.n .e [5,9,14,23,26,27] .e) [5,10,14,23,25,27] .e) [5,11,19,22,25,31] (.n .e [5,11,20,21,25,31] .e)) [6,9,11,23,26,29] (.n (.n (.n .e [6,9,13,23,26,27] .e) [6,10,13,23,25,27] .e) [7,9,11,23,26,28] (.n .e [7,9,12,23,26,27] .e))) [7,10,12,23,25,27] (.n (.n (.n (.n .e [8,9,11,23,26,27] .e) [8,10,11,23,25,27] .e) [9,15,19,21,26,30] (.n .e [9,15,19,22,25,27] .e)) [9,15,20,21,25,27] (.n (.n (.n .e [9,16,19,21,26,29] .e) [9,17,19,21,26,28] .e) [9,18,19,21,26,27] (.n .e [10,18,19,21,25,27] .e)))))
set_option maxHeartbeats 0 in
private theorem cT5_1 : T5_1.states.all P5 = true := by decide +kernel
def T5 : ST := T5_1
private theorem imp5 : ∀ c ∈ T5.states, Impossible 5 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 4) (o := O4) (ho_tab imp4) (List.all_eq_true.mp cT5_1 c hc)
-- budget 6: 61 live sets
def O5 : List Sig → Bool := fun w => !known T5 w
def P6 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 5 0 (c.map dec) O5 O5)
def T6_1 : ST := (.n (.n (.n (.n (.n (.n .e [0,1,4,15,23,25,31] .e) [0,1,9,15,23,26,27] (.n .e [0,1,10,15,23,25,27] .e)) [0,4,9,15,23,25,29] (.n (.n .e [0,4,9,17,23,25,27] .e) [0,5,9,11,23,26,29] (.n .e [0,5,9,13,23,26,27] .e))) [0,5,10,13,23,25,27] (.n (.n (.n .e [0,7,9,11,23,26,27] .e) [0,7,10,11,23,25,27] (.n .e [0,9,15,19,21,26,29] .e)) [0,9,17,19,21,26,27] (.n (.n .e [0,10,17,19,21,25,27] .e) [1,4,9,15,23,25,28] (.n .e [1,4,9,16,23,25,27] .e)))) [1,5,9,11,23,26,28] (.n (.n (.n (.n .e [1,5,9,12,23,26,27] .e) [1,5,10,12,23,25,27] (.n .e [1,6,9,11,23,26,27] .e)) [1,6,10,11,23,25,27] (.n (.n .e [1,9,15,19,21,26,28] .e) [1,9,16,19,21,26,27] (.n .e [1,10,16,19,21,25,27] .e))) [2,5,9,11,23,25,27] (.n (.n (.n .e [2,5,11,19,21,25,31] .e) [2,9,15,19,21,25,27] (.n .e [3,4,5,11,23,25,31] .e)) [3,4,9,15,23,25,27] (.n (.n .e [3,4,15,19,21,25,31] .e) [3,5,9,11,23,26,27] .e)))) [3,5,10,11,23,25,27] (.n (.n (.n (.n (.n .e [3,9,15,19,21,26,27] .e) [3,10,15,19,21,25,27] (.n .e [4,5,9,11,23,25,30] .e)) [4,5,9,12,23,25,29] (.n (.n .e [4,5,9,13,23,25,28] .e) [4,5,9,14,23,25,27] (.n .e [4,6,9,11,23,25,29] .e))) [4,6,9,13,23,25,27] (.n (.n (.n .e [4,7,9,11,23,25,28] .e) [4,7,9,12,23,25,27] (.n .e [4,8,9,11,23,25,27] .e)) [4,9,15,19,21,25,30] (.n (.n .e [4,9,16,19,21,25,29] .e) [4,9,17,19,21,25,28] (.n .e [4,9,18,19,21,25,27] .e)))) [5,9,11,19,21,26,30] (.n (.n (.n (.n .e [5,9,11,19,22,25,27] .e) [5,9,11,20,21,25,27] (.n .e [5,9,12,19,21,26,29] .e)) [5,9,13,19,21,26,28] (.n (.n .e [5,9,14,19,21,26,27] .e) [5,10,14,19,21,25,27] (.n .e [6,9,11,19,21,26,29] .e))) [6,9,13,19,21,26,27] (.n (.n (.n .e [6,10,13,19,21,25,27] .e) [7,9,11,19,21,26,28] (.n .e [7,9,12,19,21,26,27] .e)) [7,10,12,19,21,25,27] (.n (.n .e [8,9,11,19,21,26,27] .e) [8,10,11,19,21,25,27] .e)))))
set_option maxHeartbeats 0 in
private theorem cT6_1 : T6_1.states.all P6 = true := by decide +kernel
def T6 : ST := T6_1
private theorem imp6 : ∀ c ∈ T6.states, Impossible 6 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 5) (o := O5) (ho_tab imp5) (List.all_eq_true.mp cT6_1 c hc)
-- budget 7: 42 live sets
def O6 : List Sig → Bool := fun w => !known T6 w
def P7 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 6 0 (c.map dec) O6 O6)
def T7_1 : ST := (.n (.n (.n (.n (.n (.n .e [0,1,4,5,11,23,25,31] .e) [0,1,4,9,15,23,25,27] .e) [0,1,4,15,19,21,25,31] (.n (.n .e [0,1,5,9,11,23,26,27] .e) [0,1,5,10,11,23,25,27] .e)) [0,1,9,15,19,21,26,27] (.n (.n (.n .e [0,1,10,15,19,21,25,27] .e) [0,4,5,9,11,23,25,29] .e) [0,4,5,9,13,23,25,27] (.n .e [0,4,7,9,11,23,25,27] .e))) [0,4,9,15,19,21,25,29] (.n (.n (.n (.n .e [0,4,9,17,19,21,25,27] .e) [0,5,9,11,19,21,26,29] .e) [0,5,9,13,19,21,26,27] (.n (.n .e [0,5,10,13,19,21,25,27] .e) [0,7,9,11,19,21,26,27] .e)) [0,7,10,11,19,21,25,27] (.n (.n (.n .e [1,4,5,9,11,23,25,28] .e) [1,4,5,9,12,23,25,27] .e) [1,4,6,9,11,23,25,27] (.n .e [1,4,9,15,19,21,25,28] .e)))) [1,4,9,16,19,21,25,27] (.n (.n (.n (.n (.n .e [1,5,9,11,19,21,26,28] .e) [1,5,9,12,19,21,26,27] .e) [1,5,10,12,19,21,25,27] (.n (.n .e [1,6,9,11,19,21,26,27] .e) [1,6,10,11,19,21,25,27] .e)) [2,5,9,11,19,21,25,27] (.n (.n (.n .e [3,4,5,9,11,23,25,27] .e) [3,4,5,11,19,21,25,31] .e) [3,4,9,15,19,21,25,27] (.n .e [3,5,9,11,19,21,26,27] .e))) [3,5,10,11,19,21,25,27] (.n (.n (.n (.n .e [4,5,9,11,19,21,25,30] .e) [4,5,9,12,19,21,25,29] .e) [4,5,9,13,19,21,25,28] (.n .e [4,5,9,14,19,21,25,27] .e)) [4,6,9,11,19,21,25,29] (.n (.n (.n .e [4,6,9,13,19,21,25,27] .e) [4,7,9,11,19,21,25,28] .e) [4,7,9,12,19,21,25,27] (.n .e [4,8,9,11,19,21,25,27] .e)))))
set_option maxHeartbeats 0 in
private theorem cT7_1 : T7_1.states.all P7 = true := by decide +kernel
def T7 : ST := T7_1
private theorem imp7 : ∀ c ∈ T7.states, Impossible 7 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 6) (o := O6) (ho_tab imp6) (List.all_eq_true.mp cT7_1 c hc)
-- budget 8: 12 live sets
def O7 : List Sig → Bool := fun w => !known T7 w
def P8 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 7 0 (c.map dec) O7 O7)
def T8_1 : ST := (.n (.n (.n (.n .e [0,1,4,5,9,11,23,25,27] .e) [0,1,4,5,11,19,21,25,31] (.n .e [0,1,4,9,15,19,21,25,27] .e)) [0,1,5,9,11,19,21,26,27] (.n (.n .e [0,1,5,10,11,19,21,25,27] .e) [0,4,5,9,11,19,21,25,29] .e)) [0,4,5,9,13,19,21,25,27] (.n (.n (.n .e [0,4,7,9,11,19,21,25,27] .e) [1,4,5,9,11,19,21,25,28] .e) [1,4,5,9,12,19,21,25,27] (.n (.n .e [1,4,6,9,11,19,21,25,27] .e) [3,4,5,9,11,19,21,25,27] .e)))
set_option maxHeartbeats 0 in
private theorem cT8_1 : T8_1.states.all P8 = true := by decide +kernel
def T8 : ST := T8_1
private theorem imp8 : ∀ c ∈ T8.states, Impossible 8 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 7) (o := O7) (ho_tab imp7) (List.all_eq_true.mp cT8_1 c hc)
-- budget 9: 1 live sets
def O8 : List Sig → Bool := fun w => !known T8 w
def P9 (c : List Nat) : Bool := decide (c.map dec).Nodup && !(stepTest 8 0 (c.map dec) O8 O8)
def T9_1 : ST := (.n .e [0,1,4,5,9,11,19,21,25,27] .e)
set_option maxHeartbeats 0 in
private theorem cT9_1 : T9_1.states.all P9 = true := by decide +kernel
def T9 : ST := T9_1
private theorem imp9 : ∀ c ∈ T9.states, Impossible 9 0 (c.map dec) := fun c hc =>
  imp_of_lvl (k := 8) (o := O8) (ho_tab imp8) (List.all_eq_true.mp cT9_1 c hc)
set_option maxHeartbeats 0 in
-- every sublist of the inputs either misses a (positive, negative) pair or is a stored set of budget 9
private theorem checked : raw.sublists.all
    (fun l => unionSep false l != top || known T9 l) = true := by decide +kernel
theorem lower : ¬ PEqualNP.Represents.RepSizeAtMost table 9 := by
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
  exact imp9 c hcm k (hk.trans hs) (by rw [hce, hS]; exact restrict_live live)

end PEqualNP.Outside.L_meta_60560.Lower

theorem PEqualNP.Outside.L_meta_60560 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1897459 : ℕ).testBit (6 * u.val + v.val)) 9) :=
  PEqualNP.Outside.L_meta_60560.Lower.lower
