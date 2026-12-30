import Mapping.Meeting

/-! A four-point teaching set, even if the proposed word is inconsistent. -/
noncomputable section
namespace Mapping
open Finset

theorem Side.step_bound {K p q i j : ℕ} {z : Trace} {x : ℝ} (h : Side K z x p q)
    (he : i+q = j+p) (hj : j ≤ K) (hh : i < p ∨ q < j)
    (u : ℝ) :
    1 ≤ height z u j - height z u i + (height z u p - height z u q) := by
  have hi : i ≤ K := by have := h.before; omega
  have hs : 0 < height z x j - height z x i + (height z x p - height z x q) := by
    rcases hh with hp|hq
    · linarith [h.first i hp,h.bottom j hj]
    · linarith [h.last j hj hq,h.top i hi]
  have eq (a : ℝ) : height z a j - height z a i + (height z a p - height z a q) =
      (↑(z j - z i + (z p - z q)):ℝ) := by
    have hh' : (i:ℝ)+q = j+p := by exact_mod_cast he
    unfold height
    push_cast
    linear_combination a * hh'
  rw [eq] at hs
  have h₁ : 1 ≤ z j - z i + (z p - z q) :=
    Int.add_one_le_of_lt (by exact_mod_cast hs)
  rw [eq]; exact_mod_cast h₁

theorem Side.shift {K p q i j : ℕ} {z : Trace} {x : ℝ} (h : Side K z x p q)
    (he : i+q = j+p) (hj : j ≤ K) (hh : i < p ∨ q < j)
    {u : ℝ} (hu : height z u p - height z u q < 1) :
    height z u i < height z u j := by
  linarith only [h.step_bound he hj hh u,hu]

/-- A greater slope can only move the active constraints to the left
and right. A unit integrality gap prevents crossing either endpoint. -/
theorem Side.controls {K p q : ℕ} {z : Trace} {x u : ℝ} (h : Side K z x p q)
    (hx : x ≤ u) (hu : height z u p - height z u q < 1) :
    ∀ i ≤ K, height z u q ≤ height z u i ∧ height z u i ≤ height z u p := by
  have hp := h.before
  have hq := h.bound
  have hn : (range (K+1)).Nonempty := ⟨0,by simp⟩
  obtain ⟨a,ha,high⟩ := exists_max_image _ (height z u) hn
  obtain ⟨b,hb,low⟩ := exists_min_image _ (height z u) hn
  rw [mem_range] at ha hb
  have ha' : p ≤ a := by
    by_contra! hpa
    have hd := h.shift (i:=a) (j:=a+q-p) (by omega) (by omega) (Or.inl hpa) hu
    exact (not_le_of_gt hd) (high _ (mem_range.mpr (by omega)))
  have hb' : b ≤ q := by
    by_contra! hqb
    have hd := h.shift (i:=b+p-q) (j:=b) (by omega) (by omega) (Or.inr hqb) hu
    exact (not_le_of_gt hd) (low _ (mem_range.mpr (by omega)))
  intro i hi
  constructor
  · refine le_trans ?_ (low i (mem_range.mpr (by omega)))
    have h₀ := h.bottom b (by omega)
    have h₁ : (b:ℝ) ≤ q := by exact_mod_cast hb'
    unfold height at h₀ ⊢
    nlinarith
  · refine le_trans (high i (mem_range.mpr (by omega))) ?_
    have h₀ := h.top a (by omega)
    have h₁ : (p:ℝ) ≤ a := by exact_mod_cast ha'
    unfold height at h₀ ⊢
    nlinarith

theorem Side.right {K p q : ℕ} {z : Trace} {x u v : ℝ} (h : Side K z x p q)
    (hx : x ≤ u) (hp : height z u p ≤ v) (hq : v < height z u q + 1) :
    Fits K z u v := by
  intro i hi
  have hh := h.controls hx (u:=u) (by linarith) i hi
  exact ⟨hh.2.trans hp,by linarith [hh.1]⟩

theorem Side.left {K s t : ℕ} {z : Trace} {x u v : ℝ} (h : Side K (-z) (-x) s t)
    (hx : u ≤ x) (ht : height z u t ≤ v) (hs : v < height z u s + 1) :
    Fits K z u v := by
  have hw : height (-z) (-u) s - height (-z) (-u) t < 1 := by
    simp only [flipped]; linarith
  intro i hi
  have hh := h.controls (neg_le_neg hx) hw i hi
  simp only [flipped] at hh
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem four_lines {K : ℕ} (hk : 0 < K) (z : Trace) :
    ∃ S : Finset ℕ, S ⊆ range (K+1) ∧ S.card ≤ 4 ∧
      ∀ u v : ℝ, (∀ i ∈ S, height z u i ≤ v ∧ v < height z u i + 1) → Fits K z u v := by
  obtain ⟨x,p,q,s,t,h₁,h₂⟩ := both_sides hk z
  refine ⟨{p,q,s,t},?_,?_,?_⟩
  · have hp := h₁.before
    have hq := h₁.bound
    have hs := h₂.before
    have ht := h₂.bound
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply mem_range.mpr
    omega
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  intro u v hv
  rcases le_total x u with h|h
  · exact h₁.right h (hv p (by simp)).1 (hv q (by simp)).2
  · exact h₂.left h (hv t (by simp)).1 (hv s (by simp)).2

theorem agree_of_fits {K : ℕ} {z w : Trace} {u v : ℝ}
    (hz : Fits K z u v) (hw : Fits K w u v) (i : ℕ) (hi : i ≤ K) : z i = w i := by
  obtain ⟨ha,hb⟩ := hz i hi
  obtain ⟨hc,hd⟩ := hw i hi
  unfold height at *
  have h₁ : (z i:ℝ) < w i + 1 := by linarith
  have h₂ : (w i:ℝ) < z i + 1 := by linarith
  have hh : z i < w i + 1 := by exact_mod_cast h₁
  have ht : w i < z i + 1 := by exact_mod_cast h₂
  omega

/-- Extended teaching dimension at most four, for arbitrary target words.
The learner only asks positions in the given prefix. -/
theorem four_positions {K : ℕ} (hk : 0 < K) (z : Trace) :
    ∃ S : Finset ℕ, S ⊆ range (K+1) ∧ S.card ≤ 4 ∧
      ∀ (w : Trace) (u v : ℝ), Fits K w u v → (∀ i ∈ S, w i = z i) →
        ∀ i ≤ K, w i = z i := by
  obtain ⟨S,hS,hc,h⟩ := four_lines hk z
  refine ⟨S,hS,hc,?_⟩
  intro w u v hw agree
  refine agree_of_fits hw (h u v ?_)
  intro i hi
  have he := hw i (Nat.lt_succ_iff.mp (mem_range.mp (hS hi)))
  unfold height at he ⊢
  rwa [agree i hi] at he

end Mapping
