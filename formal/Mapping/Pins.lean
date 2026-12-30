import Mapping.SharpSix

/-! For a nearest-even word admitting no floor description, a triple
of observed *values* forces the parameters. With strict interpolation
the same triple works for parity observations. -/
noncomputable section
namespace Mapping
open Finset
open scoped Classical

variable {K : ℕ} {z w key : Trace} {x y u v : ℝ}

def FloorWord (K : ℕ) (z : Trace) : Prop := ∃ a b, Fits K z a b

def Pins (K : ℕ) (z : Trace) (J : Finset ℕ) (x y : ℝ) : Prop :=
  J ⊆ range (K+1) ∧ J.card ≤ 3 ∧
  ∀ u v : ℝ, (∀ i ∈ J, Band z u v i) →
    u = x ∧ v = y ∧ ∃ j ∈ J, v = height z u j + 1

private theorem wedge {p q s t : ℕ}
    (hp : p < q) (hs : s < t) (hu : q ≤ K) (hv : t ≤ K)
    (ha : p = t ∨ q = s)
    (hm : height z x q = height z x s) (hn : height z x p = height z x t)
    (hw : 1 ≤ height z x p-height z x q) :
    ∃ J, Pins K z J x (height z x p) := by
  let J := ({p,q,s,t} : Finset ℕ)
  refine ⟨J,?_,?_,?_⟩
  · intro i hi
    simp only [J,mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  · have tri (a b c : ℕ) : ({a,b,c} : Finset ℕ).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ (le_of_eq (card_singleton _)))))
    rcases ha with ha|ha
    · have he : J = {q,s,t} := by ext i; simp [J,ha]
      rw [he]
      exact tri _ _ _
    · have he : J = {p,s,t} := by ext i; simp [J,ha]
      rw [he]
      exact tri _ _ _
  intro a b h
  have h₁ := (h p (by simp [J])).1
  have h₂ := (h q (by simp [J])).2
  have h₃ := (h t (by simp [J])).1
  have h₄ := (h s (by simp [J])).2
  have he : a = x := by
    have hp' : (p:ℝ) < q := by exact_mod_cast hp
    have hs' : (s:ℝ) < t := by exact_mod_cast hs
    unfold height at h₁ h₂ h₃ h₄ hm hn hw
    apply le_antisymm
    · apply le_of_not_gt
      intro hax
      linarith only [h₁,h₂,hw,mul_pos (sub_pos.mpr hp') (sub_pos.mpr hax)]
    · apply le_of_not_gt
      intro hax
      linarith only [h₃,h₄,hw,hm,hn,mul_pos (sub_pos.mpr hs') (sub_pos.mpr hax)]
  subst a
  exact ⟨rfl,by linarith, q,by simp [J],by linarith⟩

theorem three_values (hk : 0 < K) (hf : ¬ FloorWord K z) :
    ∃ J x y, Pins K z J x y := by
  obtain ⟨x,p,q,s,t,h,g⟩ := both_sides hk z
  obtain ⟨hn,hm⟩ := opposite h g
  have hw : 1 ≤ height z x p-height z x q := by
    by_contra! hw
    exact hf ⟨x,height z x p,h.right le_rfl le_rfl (by linarith)⟩
  have hp := h.before
  have hs := g.before
  have ht := g.bound
  have hq := h.bound
  rcases lt_or_ge s p with hd|hd
  · obtain ⟨J,hJ⟩ := wedge hp hd hq (by omega : p ≤ K) (Or.inl rfl) hm rfl hw
    exact ⟨J,_,_,hJ⟩
  · have hps : p < s := lt_of_le_of_ne hd (by intro he; rw [he] at hw; linarith)
    obtain ⟨J,hJ⟩ := wedge hps hs (by omega : s ≤ K) ht (Or.inr rfl) rfl hn
      (by linarith : 1 ≤ height z x p-height z x s)
    exact ⟨J,_,_,hJ⟩


def Certifies (K : ℕ) (z key : Trace) (J : Finset ℕ) : Prop :=
  ∀ w, w 0 = 0 → w K = z K → Competitor K w key →
    (∀ i ∈ J, bit w i = bit z i) → ∀ i ≤ K, w i = z i

def Batch (K : ℕ) (z key : Trace) (n : ℕ) : Prop :=
  ∃ J : Finset ℕ, (∀ i ∈ J, 0 < i ∧ i < K) ∧ J.card ≤ n ∧ Certifies K z key J

theorem Pins.forces {J} (h : Pins K z J x y) (hw : Competitor K w key)
    (he : ∀ i ∈ J, w i = z i) : EvenFit K w key x y := by
  obtain ⟨hs,_,hc⟩ := h
  rcases hw with ⟨a,b,hf⟩|⟨a,b,hf⟩
  · obtain ⟨_,_,j,hj,ht⟩ := hc a b (by
      intro i hi
      have hi' := hf i (Nat.lt_succ_iff.mp (mem_range.mp (hs hi)))
      unfold Band
      unfold height at hi' ⊢
      rw [he i hi] at hi'
      exact ⟨hi'.1,hi'.2.le⟩)
    have h₁ := (hf j (Nat.lt_succ_iff.mp (mem_range.mp (hs hj)))).2
    unfold height at h₁ ht
    rw [he j hj] at h₁
    exact (h₁.ne ht).elim
  · obtain ⟨rfl,rfl,_⟩ := hc a b (by
      intro i hi
      have hi' := (hf i (Nat.lt_succ_iff.mp (mem_range.mp (hs hi)))).1
      unfold Band height at hi' ⊢
      rwa [he i hi] at hi')
    exact hf

theorem three_bits (hk : 0 < K) (h₀ : z 0 = 0) (hf : ¬ FloorWord K z)
    (hz : Competitor K z key) (hs : Chord K z) : Batch K z key 3 := by
  obtain ⟨J,x,y,h⟩ := three_values hk hf
  refine ⟨J.filter fun i => 0 < i ∧ i < K,fun _ hi => (mem_filter.mp hi).2,
    (card_filter_le _ _).trans h.2.1,?_⟩
  intro w hw he hm hb
  apply even_unique _ (h.forces hz (fun i _ => rfl))
  apply h.forces hm
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp (h.1 hi))
  by_cases hmid : 0 < i ∧ i < K
  · exact chord_lift hs (competitor_chord hm hw) (h₀.trans hw.symm) he.symm i hi'
      (hb i (mem_filter.mpr ⟨hi,hmid⟩))
  rcases (show i=0 ∨ i=K by omega) with rfl | rfl
  · exact hw.trans h₀.symm
  · exact he

end Mapping
