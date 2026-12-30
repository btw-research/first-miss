import Mapping.Tree

/-!
# The logarithmic parity decision theorem

At each nontrivial node with known endpoint, some question removes at
least a fifth of all surviving words for either answer. This proof only
counts certificates. It does not require computing a polygon centroid.
-/
noncomputable section
namespace Mapping
open Finset
open scoped Classical

theorem split_excess {K : ℕ} (hk : 0 < K) (S : Finset Trace) (hs : ∀ z ∈ S, Word K z)
    (he : UniformAt S K) (hn : 1 < S.card) :
    ∃ i ≤ K, ∀ b : Bool, 4*(branch S i b).card ≤ 3*S.card + 1 := by
  by_contra! bad
  have common : ∀ i : ℕ, ∃ a : ℤ, i ≤ K →
      4*(S.filter (fun z => z i ≠ a)).card + 1 < S.card := by
    intro i
    by_cases hi : i ≤ K
    · obtain ⟨b,hb⟩ := bad i hi
      have hpos : 0 < (branch S i b).card := by omega
      obtain ⟨w,hw⟩ := card_pos.mp hpos
      refine ⟨w i,fun _ => ?_⟩
      have hsub : branch S i b ⊆ S.filter (fun z => z i = w i) := by
        intro z hz
        obtain ⟨hz',hz''⟩ := mem_filter.mp hz
        obtain ⟨hw',hw''⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hz',lift (hs z hz') (hs w hw') (he z hz' w hw') hi le_rfl hk
          (hz''.trans hw''.symm)⟩
      have hcard := card_le_card hsub
      have hc := filter_card_add_filter_neg_card_eq_card (s:=S) (fun z => z i = w i)
      change 4*(S.filter (fun z => ¬z i = w i)).card + 1 < S.card
      omega
    · exact ⟨0,fun h => (hi h).elim⟩
  choose z hz using common
  obtain ⟨J,hJ,hc,hw⟩ := four_positions hk z
  let misses := fun i => S.filter (fun w => w i ≠ z i)
  let keep := S.filter fun w => ∀ i ∈ J, w i = z i
  have agree (w) (h : w ∈ keep) : ∀ i ≤ K, w i = z i := by
    obtain ⟨hw',he'⟩ := mem_filter.mp h
    obtain ⟨x,y,_,hm⟩ := (hs w hw').model
    exact hw _ x y hm he'
  have small : keep.card ≤ 1 := by
    refine card_le_one.mpr fun w h₁ v h₂ => ?_
    exact (hs _ (mem_filter.mp h₁).1).ext (hs _ (mem_filter.mp h₂).1)
      (fun i hi => (agree w h₁ i hi).trans (agree v h₂ i hi).symm)
  have all : S ⊆ keep ∪ J.biUnion misses := by
    intro w h
    by_cases hf : ∀ i ∈ J, w i = z i
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hf⟩)
    push_neg at hf
    obtain ⟨i,hi,hy⟩ := hf
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h,hy⟩⟩)
  have total : (J.biUnion misses).card ≤ 4*((S.card-2)/4) := calc
    _ ≤ ∑ i ∈ J, (misses i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ J, (S.card-2)/4 := by
      apply sum_le_sum
      intro i hi
      have hb := hz i (Nat.lt_succ_iff.mp (mem_range.mp (hJ hi)))
      unfold misses
      omega
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; gcongr
  have ht := (card_le_card all).trans (card_union_le _ _)
  omega

theorem split {K : ℕ} (hk : 0 < K) (S : Finset Trace) (hs : ∀ z ∈ S, Word K z)
    (he : UniformAt S K) (hn : 1 < S.card) :
    ∃ i ≤ K, ∀ b : Bool, 5*(branch S i b).card ≤ 4*S.card := by
  obtain ⟨i,hi,hi'⟩ := split_excess hk S hs he hn
  refine ⟨i,hi,fun b => ?_⟩
  have := hi' b
  omega

theorem after_endpoint {K : ℕ} (hk : 0 < K) (d : ℕ) (S : Finset Trace)
    (hs : ∀ z ∈ S, Word K z) (he : UniformAt S K)
    (hsize : S.card*4^d ≤ 5^d) : Solves K S d := by
  induction d generalizing S with
  | zero =>
    simp only [pow_zero,mul_one] at hsize
    exact solved hsize
  | succ d ih =>
    by_cases hn : 1 < S.card
    · obtain ⟨i,hi,hb⟩ := split hk S hs he hn
      apply ask_one hi
      intro b
      have hh := branch_subset S i b
      apply ih _ (fun z hz => hs _ (hh hz)) (fun z hz w hw => he z (hh hz) w (hh hw))
      rw [pow_succ,pow_succ] at hsize
      have h₁ := Nat.mul_le_mul_right (4^d) (hb b)
      nlinarith only [h₁,hsize]
    · exact solved (by omega)

theorem size_depth {n d : ℕ} (h : n ≤ 2^d) : n*4^(4*d) ≤ 5^(4*d) := by
  rw [pow_mul,pow_mul]
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

/-- Every fixed-rate floor trace with rate in [0,1] and initial index zero
can be learned exactly from parity alone. No access beyond K is needed.
An unknown initial parity costs one more query to normalize. -/
theorem logarithmic {K d : ℕ} (hk : 0 < K) (hd : K+1 ≤ 2^d) :
    ∃ t : Tree, t.last ≤ K ∧ t.depth ≤ 37*d+1 ∧
      ∀ z : Trace, Word K z → t.run z = z := by
  obtain ⟨S,hs,hc⟩ := catalog hk
  have h : Solves K S (4*(d*8)+5*d+1) := by
    apply endpoint S (fun z h => (hs z).mp h)
    intro U hu he
    rw [min_eq_left (by omega : K ≤ 2^d)] at he
    apply after_endpoint hk _ _ (fun z h => (hs z).mp (hu h)) he
    apply size_depth
    rw [pow_mul]
    exact (card_le_card hu).trans (hc.trans (Nat.pow_le_pow_left hd _))
  obtain ⟨t,ht,ht',hh⟩ := h
  exact ⟨t,ht,by omega,fun z hz => hh z ((hs z).mpr hz)⟩

end Mapping
