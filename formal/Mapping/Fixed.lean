import Mapping.SharpRate

/-!
# Nonadaptive recovery

A marker at every positive index is necessary for a universal, fixed
query list. Two neighboring step functions give the obstruction.
-/
noncomputable section
namespace Mapping
open Finset

def jump (K i : ℕ) : Trace := fun j => if i ≤ j ∧ j ≤ K then 1 else 0

theorem jump_word {K i : ℕ} (hi : 0 < i) (hu : i ≤ K+1) : Word K (jump K i) := by
  have hp : (0:ℝ) < K+1 := by positivity
  have h₁ : (0:ℝ) < i := by exact_mod_cast hi
  have h₂ : (i:ℝ) ≤ K+1 := by exact_mod_cast hu
  refine ⟨if_neg (by omega),fun j hj => if_neg (by omega),1/((K:ℝ)+1),
    ((K:ℝ)+1-i)/(K+1),⟨by positivity,(div_le_one hp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) K])⟩,?_⟩
  intro j hj
  have hj' : (j:ℝ) ≤ K := by exact_mod_cast hj
  have hj₀ := Nat.cast_nonneg (α:=ℝ) j
  unfold height
  rw [← mul_div_assoc,mul_one,sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  rw [show (jump K i j:ℝ)-j/((K:ℝ)+1)+1=jump K i j+1-j/((K:ℝ)+1) by ring,
    lt_sub_iff_add_lt,← add_div,div_lt_iff₀ hp]
  simp only [jump,hj,and_true]
  rcases le_or_gt i j with h|h
  · have h' : (i:ℝ) ≤ j := by exact_mod_cast h
    rw [if_pos h,Int.cast_one]
    constructor <;> linarith
  · have h' : (j:ℝ) < i := by exact_mod_cast h
    rw [if_neg (not_le_of_gt h),Int.cast_zero]
    constructor <;> linarith

theorem nonadaptive {K : ℕ} {Q : Finset ℕ}
    (ok : ∀ z w : Trace, Word K z → Word K w →
      (∀ i ∈ Q, bit z i = bit w i) → z = w) :
    ∀ i, 0 < i → i ≤ K → i ∈ Q := by
  intro i hi hu
  by_contra h
  have he := ok (jump K i) (jump K (i+1)) (jump_word hi (by omega))
    (jump_word (by omega) (by omega)) (by
      intro j hj
      have hj' : i ≠ j := fun hh => h (hh.symm ▸ hj)
      unfold bit jump
      simp only [show (i ≤ j ∧ j ≤ K) ↔ (i+1 ≤ j ∧ j ≤ K) by omega])
  have ht := congrFun he i
  simp [jump,hu] at ht

/-- For a proposed rate and phase, a supplied endpoint leaves at most
four parity checks. The endpoint itself may have an arbitrary value. -/
theorem test_known_total {K : ℕ} (hk : 0 < K) (z : Trace) (hz : Word K z) :
    ∃ J : Finset ℕ, J ⊆ range (K+1) ∧ J.card ≤ 4 ∧
      ∀ w : Trace, Word K w → w K = z K → (∀ i ∈ J, bit w i = bit z i) → w = z := by
  obtain ⟨S,hS,hc,hw⟩ := four_positions hk z
  refine ⟨S,hS,hc,?_⟩
  intro w h he hb
  obtain ⟨u,v,_,hf⟩ := h.model
  apply h.ext hz
  apply hw w u v hf
  intro i hi
  have ht := Nat.lt_succ_iff.mp (mem_range.mp (hS hi))
  exact lift h hz he ht le_rfl hk (hb i hi)

end Mapping
