import Mapping.Lift

/-! Binary decision trees for exact recovery. Query depth includes repeated reads. -/
noncomputable section
namespace Mapping
open Finset
open scoped Classical

inductive Tree where
  | leaf (out : Trace)
  | ask (i : ℕ) (no yes : Tree)

def Tree.depth : Tree → ℕ
  | .leaf _ => 0
  | .ask _ a b => max a.depth b.depth + 1

def Tree.last : Tree → ℕ
  | .leaf _ => 0
  | .ask i a b => max i (max a.last b.last)

def Tree.run (z : Trace) : Tree → Trace
  | .leaf out => out
  | .ask i a b => if bit z i then b.run z else a.run z

def Solves (K : ℕ) (S : Finset Trace) (d : ℕ) : Prop :=
  ∃ t : Tree, t.last ≤ K ∧ t.depth ≤ d ∧ ∀ z ∈ S, t.run z = z

def branch (S : Finset Trace) (i : ℕ) (b : Bool) :=
  S.filter fun z => bit z i = b

theorem Solves.weaken {K : ℕ} {S : Finset Trace} {d e : ℕ}
    (h : Solves K S d) (hd : d ≤ e) : Solves K S e := by
  obtain ⟨t,ht,hd',he⟩ := h
  exact ⟨t,ht,hd'.trans hd,he⟩

theorem solved {K d : ℕ} {S : Finset Trace} (h : S.card ≤ 1) : Solves K S d := by
  by_cases hs : S.Nonempty
  · obtain ⟨w,hw⟩ := hs
    exact ⟨.leaf w,Nat.zero_le _,Nat.zero_le _,fun z hz => card_le_one.mp h w hw z hz⟩
  · refine ⟨.leaf 0,Nat.zero_le _,Nat.zero_le _,?_⟩
    exact fun z hz => (hs ⟨z,hz⟩).elim

theorem ask_one {K d i : ℕ} {S : Finset Trace} (hi : i ≤ K)
    (branches : ∀ b, Solves K (branch S i b) d) : Solves K S (d+1) := by
  obtain ⟨a,ha,ha',fa⟩ := branches false
  obtain ⟨b,hb,hb',fb⟩ := branches true
  refine ⟨.ask i a b,max_le hi (max_le ha hb),Nat.succ_le_succ (max_le ha' hb'),?_⟩
  intro z hz
  rw [Tree.run]
  cases het : bit z i with
  | false => exact fa _ (mem_filter.mpr ⟨hz,het⟩)
  | true => exact fb _ (mem_filter.mpr ⟨hz,het⟩)

theorem branch_subset (S : Finset Trace) (i : ℕ) (b : Bool) : branch S i b ⊆ S :=
  filter_subset _ _

def UniformAt (S : Finset Trace) (i : ℕ) := ∀ z ∈ S, ∀ w ∈ S, z i = w i

theorem query_set {K d : ℕ} {J : Finset ℕ} (hj : J ⊆ range (K+1)) (S : Finset Trace)
    (next : ∀ U ⊆ S, (∀ i ∈ J, ∀ z ∈ U, ∀ w ∈ U, bit z i = bit w i) → Solves K U d) :
    Solves K S (d+J.card) := by
  induction J using Finset.induction_on generalizing S with
  | empty =>
    simpa using next S (Subset.refl _) (by simp)
  | @insert a s ha ih =>
    rw [card_insert_of_not_mem ha,← Nat.add_assoc]
    apply ask_one (i:=a) (Nat.lt_succ_iff.mp (mem_range.mp (hj (mem_insert_self _ _))))
    intro b
    apply ih (Subset.trans (subset_insert _ _) hj)
    intro U hu hv
    apply next U (Subset.trans hu (branch_subset _ _ _))
    intro i hi z hz w hw
    rcases mem_insert.mp hi with rfl|hi'
    · exact (mem_filter.mp (hu hz)).2.trans (mem_filter.mp (hu hw)).2.symm
    · exact hv i hi' z hz w hw

theorem endpoint {K d e : ℕ} (S : Finset Trace) (hs : ∀ z ∈ S, Word K z)
    (next : ∀ U ⊆ S, UniformAt U (min K (2^d)) → Solves K U e) :
    Solves K S (e+5*d+1) := by
  induction d generalizing e with
  | zero =>
    norm_num
    by_cases hk : K = 0
    · apply Solves.weaken (next S (Subset.refl _) ?_) (by omega)
      simp only [hk,zero_min]
      exact fun z hz w hw => (hs _ hz).initial.trans (hs _ hw).initial.symm
    have hp : 1 ≤ K := by omega
    rw [pow_zero,min_eq_right hp] at next
    apply ask_one hp
    intro b
    apply next _ (branch_subset _ _ _)
    intro z hz w hw
    have h₁ := (hs _ (mem_filter.mp hz).1).bounds _ hp
    have h₂ := (hs _ (mem_filter.mp hw).1).bounds _ hp
    have hh := same_bit ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    omega
  | succ d ih =>
    rw [show e+5*(d+1)+1 = (e+5)+5*d+1 by omega]
    apply ih
    intro U hu he
    by_cases hk : 2^d ≤ K
    · rw [min_eq_right hk] at he
      by_cases hn : U.Nonempty
      · obtain ⟨v,hv⟩ := hn
        have hb := (hs _ (hu hv)).bounds _ hk
        obtain ⟨J,hJ,hc,hh⟩ := five_bits hk (min_le_left K (2^(d+1)))
          (min_le_right K (2^(d+1))) hb.1 hb.2
        have hsub : J ⊆ range (K+1) :=
          Subset.trans hJ (range_mono (Nat.succ_le_succ (min_le_left _ _)))
        apply Solves.weaken (query_set (d:=e) hsub U ?_) (by omega)
        intro V hV hbit
        apply next _ (Subset.trans hV hu)
        intro z hz w hw
        exact hh (hs _ (hu (hV hz))) (hs _ (hu (hV hw))) (he z (hV hz) v hv)
          (he w (hV hw) v hv) (fun i hi => hbit i hi z hz w hw)
      · exact solved (by rw [not_nonempty_iff_eq_empty.mp hn]; simp)
    · have hk' : K ≤ 2^(d+1) := by rw [pow_succ]; omega
      rw [min_eq_left (by omega : K ≤ 2^d)] at he
      apply Solves.weaken (next U hu ?_) (by omega)
      rw [min_eq_left hk']
      exact he

end Mapping
