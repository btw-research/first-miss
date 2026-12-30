import Mapping.Contacts

/-! All nondefining contacts lie at two parameter values. -/
noncomputable section
namespace Mapping
open Finset
open scoped Classical

variable {K p q s t : ℕ} {z : Trace} {x : ℝ}

theorem strict_middle (h : Side K z x p q) (g : Side K (-z) (-x) s t)
    {a b : ℝ} (hf : Fits K z a b) : height z x p - height z x q < 1 := by
  have hp := h.before
  have hq := h.bound
  have hs := g.before
  have ht := g.bound
  rcases le_total x a with hx|hx
  · have hpr : (p:ℝ) < q := by exact_mod_cast hp
    have hl := (hf p (by omega)).1
    have hu := (hf q hq).2
    unfold height at hl hu ⊢
    nlinarith
  · rw [(opposite h g).1,(opposite h g).2]
    have hsr : (s:ℝ) < t := by exact_mod_cast hs
    have hl := (hf t ht).1
    have hu := (hf s (by omega)).2
    unfold height at hl hu ⊢
    nlinarith

private theorem extreme_point (z : Trace) {p q : ℕ} (hp : p < q) :
    ∃ A : ℝ × ℝ, ∀ u v, Corner z p q u v → (u,v) = A := by
  by_cases h : ∃ u v, Corner z p q u v
  · obtain ⟨x,y,h⟩ := h
    exact ⟨(x,y),fun _ _ hh => Prod.ext (Corner.unique hp hh h).1 (Corner.unique hp hh h).2⟩
  exact ⟨(0,0),fun u v hh => (h ⟨u,v,hh⟩).elim⟩

/-- There are four basic indices, and at most two parameter pairs at
which an unlisted index can sit on either boundary of its strip. -/
theorem two_vertices (hk : 0 < K) {a b : ℝ} (hf : Fits K z a b) :
    ∃ (J : Finset ℕ) (A B : ℝ × ℝ), J ⊆ range (K+1) ∧ J.card ≤ 4 ∧
      (∀ u v, (∀ i ∈ J, height z u i ≤ v ∧ v < height z u i + 1) → Fits K z u v) ∧
      ∀ (u v : ℝ), (∀ i ∈ J, Band z u v i) →
        (∀ i ≤ K, Band z u v i) ∧
        ∀ i ≤ K, i ∉ J → Contact z u v i → (u,v) = A ∨ (u,v) = B := by
  obtain ⟨x,p,q,s,t,h,g⟩ := both_sides hk z
  have hm := strict_middle h g hf
  have hp := h.before
  have hq := h.bound
  have hs := g.before
  have ht := g.bound
  let J : Finset ℕ := {p,q,s,t}
  have hJ : J ⊆ range (K+1) := by
    intro i hi
    simp only [J,mem_insert,mem_singleton] at hi
    rw [mem_range]; omega
  have hj : J.card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  obtain ⟨C,hC⟩ := extreme_point z hp
  obtain ⟨D,hD⟩ := extreme_point (-z) hs
  let rich := Wide K p q ∧ Wide K s t
  let A : ℝ × ℝ := if rich then (x,height z x p) else C
  let B : ℝ × ℝ := if rich then (x,height z x q+1) else (-D.1,1-D.2)
  refine ⟨J,A,B,hJ,hj,?_,?_⟩
  · intro u v hb
    rcases le_total x u with he|he
    · exact h.right he (hb p (by simp [J])).1 (hb q (by simp [J])).2
    · exact g.left he (hb t (by simp [J])).1 (hb s (by simp [J])).2
  intro u v hb
  have hl := (hb p (by simp [J])).1
  have hu := (hb q (by simp [J])).2
  have h₁ := (flip_band.mpr (hb s (by simp [J]))).1
  have h₂ := (flip_band.mpr (hb t (by simp [J]))).2
  constructor
  · rcases le_total x u with he|he
    · exact h.closed he hl hu
    · exact fun i hi => flip_band.mp (g.closed (neg_le_neg he) h₁ h₂ i hi)
  intro i hi hm' hc
  simp only [J,mem_insert,mem_singleton,not_or] at hm'
  rcases lt_trichotomy x u with he|he|he
  · obtain ⟨hc',hn⟩ := h.corner he hl hu hi hm'.1 hm'.2.1 hc
    exact Or.inl (by unfold A; rw [if_neg (fun hw => hn hw.1)]; exact hC _ _ hc')
  · subst u
    have he : height z x i = height z x p ∨ height z x i = height z x q := by
      rcases hc with hc|hc
      · left; linarith [h.top i hi]
      · right; linarith [h.bottom i hi]
    have hw : rich := extra_contact h g hm hi he hm'.1 hm'.2.1 hm'.2.2.1 hm'.2.2.2
    rw [show A = (x,height z x p) from if_pos hw,show B = (x,height z x q+1) from if_pos hw]
    rcases hc with hc|hc
    · left; exact Prod.ext rfl (by dsimp; linarith [h.top i hi])
    · right; exact Prod.ext rfl (by dsimp; linarith [h.bottom i hi])
  · obtain ⟨hc',hn⟩ := g.corner (neg_lt_neg he) h₁ h₂ hi hm'.2.2.1 hm'.2.2.2 (flip_contact.mpr hc)
    have he' := hD _ _ hc'
    right
    unfold B
    rw [if_neg (fun hw => hn hw.2),← he']
    simp

end Mapping
