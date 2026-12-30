import Mapping.Guard

/-! A twelve-output clip requiring all six tests. -/
noncomputable section
namespace Mapping
open Finset

namespace Example
def proposal : Trace := fun i => (3*(i:ℤ)+1)/4
def key : Trace := fun _ => 1
def altered (atIndex : ℕ) (d : ℤ) : Trace := fun i =>
  proposal i + if i = atIndex then d else 0

theorem proposed : Fits 11 proposal (3/4) (1/4) := by
  intro i hi
  interval_cases i <;> norm_num [height,proposal]

theorem lower1 : Fits 11 (altered 1 (-1)) (7/9) (1/9) := by
  intro i hi
  interval_cases i <;> norm_num [height,altered,proposal]

theorem upper2 : Fits 11 (altered 2 1) (5/7) (4/7) := by
  intro i hi
  interval_cases i <;> norm_num [height,altered,proposal]

theorem lower9 : Fits 11 (altered 9 (-1)) (5/7) (3/7) := by
  intro i hi
  interval_cases i <;> norm_num [height,altered,proposal]

theorem upper10 : Fits 11 (altered 10 1) (7/9) (2/9) := by
  intro i hi
  interval_cases i <;> norm_num [height,altered,proposal]

theorem tie5 : Competitor 11 (altered 5 (-1)) key := by
  right
  refine ⟨3/4,1/4,?_⟩
  · intro i hi
    interval_cases i <;> norm_num [Rounds,Band,Contact,height,altered,proposal,key]

theorem tie6 : Competitor 11 (altered 6 1) key := by
  right
  refine ⟨3/4,1/2,?_⟩
  · intro i hi
    interval_cases i <;> norm_num [Rounds,Band,Contact,height,altered,proposal,key]

theorem force {S : Finset ℕ} (ok : ∀ w : Trace, w 0 = 0 → w 11 = proposal 11 →
    Competitor 11 w key → (∀ i ∈ S, bit w i = bit proposal i) →
    ∀ i ≤ 11, w i = proposal i)
    {j : ℕ} {d : ℤ} (hj : 0 < j) (hu : j < 11) (hd : d ≠ 0)
    (hc : Competitor 11 (altered j d) key) : j ∈ S := by
  by_contra hn
  have h₀ : altered j d 0 = 0 := by
    unfold altered
    rw [if_neg (by omega),add_zero]
    rfl
  have h₁ : altered j d 11 = proposal 11 := by simp [altered,show 11 ≠ j by omega]
  have hh := ok _ h₀ h₁ hc (by
    intro i hi
    have he : i ≠ j := by rintro rfl; contradiction
    simp only [bit,altered,if_neg he,add_zero]) j hu.le
  simp [altered,hd] at hh

theorem six_needed {S : Finset ℕ}
    (ok : ∀ w : Trace, w 0 = 0 → w 11 = proposal 11 → Competitor 11 w key →
      (∀ i ∈ S, bit w i = bit proposal i) → ∀ i ≤ 11, w i = proposal i) :
    6 ≤ S.card := by
  have h₁ := force ok (j:=1) (d:=-1) (by decide) (by decide) (by decide)
    (Or.inl ⟨_,_,lower1⟩)
  have h₂ := force ok (j:=2) (d:=1) (by decide) (by decide) (by decide)
    (Or.inl ⟨_,_,upper2⟩)
  have h₅ := force ok (j:=5) (d:=-1) (by decide) (by decide) (by decide) tie5
  have h₆ := force ok (j:=6) (d:=1) (by decide) (by decide) (by decide) tie6
  have h₉ := force ok (j:=9) (d:=-1) (by decide) (by decide) (by decide)
    (Or.inl ⟨_,_,lower9⟩)
  have h₁₀ := force ok (j:=10) (d:=1) (by decide) (by decide) (by decide)
    (Or.inl ⟨_,_,upper10⟩)
  have h : ({1,2,5,6,9,10} : Finset ℕ) ⊆ S := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  exact le_trans (by decide : 6 ≤ ({1,2,5,6,9,10} : Finset ℕ).card) (card_le_card h)

end Example
end Mapping
