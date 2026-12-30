import Mapping.Vertices
import Mapping.Fixed

/-! One guard per possible exceptional vertex. The prescribed parity of
a tie may vary by position, as it does after subtracting an integer slope. -/
noncomputable section
namespace Mapping
open Finset
open scoped Classical

def Rounds (z key : Trace) (u v : ℝ) (i : ℕ) : Prop :=
  Band z u v i ∧ (Contact z u v i → (z i+key i)%2 = 0)

def EvenFit (K : ℕ) (z key : Trace) (u v : ℝ) : Prop :=
  ∀ i ≤ K, Rounds z key u v i

/-- The competing sampler may land on ties at either or both endpoints. -/
def Competitor (K : ℕ) (w key : Trace) : Prop :=
  (∃ a b, Fits K w a b) ∨
    ∃ u v, EvenFit K w key u v

variable {K : ℕ} {z w key : Trace} {u v : ℝ}

private theorem guard (K : ℕ) (z key : Trace) (A : ℝ × ℝ) :
    ∃ i ≤ K, ∀ j ≤ K, Contact z A.1 A.2 j →
      (Contact z A.1 A.2 i → (z i+key i)%2 = 0) → (z j+key j)%2 = 0 := by
  by_cases h : ∃ j ≤ K, Contact z A.1 A.2 j ∧ (z j+key j)%2 ≠ 0
  · obtain ⟨j,hj,hc,ho⟩ := h
    exact ⟨j,hj,fun _ _ _ he => (ho (he hc)).elim⟩
  push_neg at h
  exact ⟨0,Nat.zero_le _,fun j hj hc _ => h j hj hc⟩

theorem six_lines (hk : 0 < K) {a b : ℝ} (hf : Fits K z a b) (key : Trace) :
    ∃ J : Finset ℕ, J ⊆ range (K+1) ∧ J.card ≤ 6 ∧
      (∀ u v, (∀ i ∈ J, height z u i ≤ v ∧ v < height z u i + 1) → Fits K z u v) ∧
      (∀ u v, (∀ i ∈ J, Rounds z key u v i) → EvenFit K z key u v) := by
  obtain ⟨S,A,B,hS,hc,h₁,h₂⟩ := two_vertices hk hf
  obtain ⟨i,hi,gi⟩ := guard K z key A
  obtain ⟨j,hj,gj⟩ := guard K z key B
  let J := insert i (insert j S)
  have sub : S ⊆ J := Subset.trans (subset_insert _ _) (subset_insert _ _)
  refine ⟨J,?_,?_,fun u v h => h₁ u v (fun a ha => h a (sub ha)),?_⟩
  · intro t ht
    simp only [J,mem_insert] at ht
    rcases ht with rfl|rfl|h
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (by omega)
    · exact hS h
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ hc)))
  intro u v h l hl
  obtain ⟨bands,contacts⟩ := h₂ u v fun t ht => (h t (sub ht)).1
  refine ⟨bands l hl,?_⟩
  intro hp
  by_cases hm : l ∈ S
  · exact (h _ (sub hm)).2 hp
  rcases contacts l hl hm hp with hA|hB
  · subst A
    exact gi l hl hp (h i (by simp [J])).2
  · subst B
    exact gj l hl hp (h j (by simp [J])).2

theorem even_unique (hz : EvenFit K z key u v) (hw : EvenFit K w key u v)
    (i : ℕ) (hi : i ≤ K) : z i = w i := by
  obtain ⟨⟨za,zb⟩,zc⟩ := hz i hi
  obtain ⟨⟨wa,wb⟩,wc⟩ := hw i hi
  unfold Contact at zc wc
  unfold height at za zb wa wb zc wc
  have hl : z i ≤ w i+1 := by exact_mod_cast (show (z i:ℝ) ≤ w i+1 by linarith)
  have hr : w i ≤ z i+1 := by exact_mod_cast (show (w i:ℝ) ≤ z i+1 by linarith)
  rcases lt_trichotomy (z i) (w i) with h|h|h
  · have he : (w i:ℝ) = z i+1 := by exact_mod_cast (show w i = z i+1 by omega)
    have ha := zc (Or.inr (by linarith))
    have hb := wc (Or.inl (by linarith))
    omega
  · exact h
  · have he : (z i:ℝ) = w i+1 := by exact_mod_cast (show z i = w i+1 by omega)
    have ha := zc (Or.inl (by linarith))
    have hb := wc (Or.inr (by linarith))
    omega

def Chord (K : ℕ) (z : Trace) : Prop :=
  ∀ i, 0 < i → i < K → |(K:ℝ)*z i-i*z K| < K

theorem floor_chord (h₀ : z 0 = 0) (hf : Fits K z u v) : Chord K z := by
  intro i hi hi'
  have h := hf i hi'.le
  have h₁ := hf 0 (by omega)
  have h₂ := hf K le_rfl
  have ha : |height z u i - height z u 0| < 1 := by
    rw [abs_lt]; constructor <;> linarith [h.1,h.2,h₁.1,h₁.2]
  have hb : |height z u i - height z u K| < 1 := by
    rw [abs_lt]; constructor <;> linarith [h.1,h.2,h₂.1,h₂.2]
  have hh : (K:ℝ)*z i-i*z K =
      ((K:ℝ)-i)*(height z u i-height z u 0)+i*(height z u i-height z u K) := by
    simp only [height,h₀,Int.cast_zero,Nat.cast_zero]
    ring
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  have ht : (i:ℝ) < K := by exact_mod_cast hi'
  rw [hh]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr ht),abs_of_pos hp]
  nlinarith

def ClosedChord (K : ℕ) (z : Trace) : Prop :=
  ∀ i, 0 < i → i < K → |(K:ℝ)*z i-i*z K| ≤ K

theorem competitor_chord (hw : Competitor K w key) (h₀ : w 0 = 0) : ClosedChord K w := by
  rcases hw with ⟨u,v,hf⟩|⟨u,v,hf⟩
  · exact fun i hi h => (floor_chord h₀ hf i hi h).le
  intro i hi hi'
  have h := (hf i hi'.le).1
  have h₁ := (hf 0 (by omega)).1
  have h₂ := (hf K le_rfl).1
  have ha : |height w u i - height w u 0| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [h.1,h.2,h₁.1,h₁.2]
  have hb : |height w u i - height w u K| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [h.1,h.2,h₂.1,h₂.2]
  have hh : (K:ℝ)*w i-i*w K =
      ((K:ℝ)-i)*(height w u i-height w u 0)+i*(height w u i-height w u K) := by
    simp only [height,h₀,Int.cast_zero,Nat.cast_zero]
    ring
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  have ht : (i:ℝ) < K := by exact_mod_cast hi'
  rw [hh]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr ht),abs_of_pos hp]
  nlinarith

theorem chord_lift (hz : Chord K z) (hw : ClosedChord K w) (h₀ : z 0 = w 0)
    (he : z K = w K) (i : ℕ) (hi : i ≤ K) (hb : bit w i = bit z i) : w i = z i := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with h|hp
  · subst i; exact h₀.symm
  rcases eq_or_lt_of_le hi with h|ht
  · subst i; exact he.symm
  have hl := abs_lt.mp (hz i hp ht)
  have hr := abs_le.mp (hw i hp ht)
  rw [he] at hl
  have hh : (0:ℝ) < K := by exact_mod_cast hp.trans ht
  have h₁ : (z i:ℝ) < w i+2 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith only [hl.2,hr.1]
  have h₂ : (w i:ℝ) < z i+2 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith only [hl.1,hr.2]
  have h₁' : z i < w i+2 := by exact_mod_cast h₁
  have h₂' : w i < z i+2 := by exact_mod_cast h₂
  have := same_bit hb
  omega

/-- With trusted endpoints, six fixed interior parity probes suffice to
verify any proposed floor word against either a floor sampler or a
nearest-even sampler, including ties at both endpoints.
Here key i records the parity offset of the original source indices. -/
theorem six_bits (hk : 0 < K) (h₀ : z 0 = 0) {a b : ℝ}
    (hf : Fits K z a b) (key : Trace) :
    ∃ J : Finset ℕ, (∀ i ∈ J, 0 < i ∧ i < K) ∧ J.card ≤ 6 ∧
      ∀ w : Trace, w 0 = 0 → w K = z K → Competitor K w key →
        (∀ i ∈ J, bit w i = bit z i) → ∀ i ≤ K, w i = z i := by
  obtain ⟨S,hS,hc,h₁,h₂⟩ := six_lines hk hf key
  let J := S.filter fun i => 0 < i ∧ i < K
  refine ⟨J,fun i hi => (mem_filter.mp hi).2,(card_filter_le _ _).trans hc,?_⟩
  intro w hw he hm hb
  have agree (i) (hi : i ∈ S) : w i = z i := by
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp (hS hi))
    by_cases h : 0 < i ∧ i < K
    · exact chord_lift (floor_chord h₀ hf) (competitor_chord hm hw)
        (h₀.trans hw.symm) he.symm i hi' (hb i (mem_filter.mpr ⟨hi,h⟩))
    rcases (show i=0 ∨ i=K by omega) with rfl|rfl
    · exact hw.trans h₀.symm
    · exact he
  rcases hm with ⟨u,v,h⟩|⟨u,v,h⟩
  · apply agree_of_fits h
    apply h₁
    intro i hi
    have ht := h i (Nat.lt_succ_iff.mp (mem_range.mp (hS hi)))
    unfold height at ht ⊢
    rwa [agree i hi] at ht
  · apply even_unique h
    apply h₂
    intro i hi
    have ht := h i (Nat.lt_succ_iff.mp (mem_range.mp (hS hi)))
    unfold Rounds Band Contact height at ht ⊢
    rwa [agree i hi] at ht

end Mapping
