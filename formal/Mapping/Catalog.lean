import Mapping.Witness

/-!
A normalized trace records displacements from zero. We set its unused
tail to zero so equality of traces means equality of the entire segment.
-/
noncomputable section
namespace Mapping
open Finset
open scoped Classical

structure Word (K : ℕ) (z : Trace) : Prop where
  initial : z 0 = 0
  tail : ∀ i, K < i → z i = 0
  model : ∃ x y : ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧ Fits K z x y

theorem Word.bounds {K : ℕ} {z : Trace} (w : Word K z) (i : ℕ) (hi : i ≤ K) :
    0 ≤ z i ∧ z i ≤ i := by
  obtain ⟨x,y,hx,hm⟩ := w.model
  obtain ⟨h₀,h₁⟩ := hm 0 (by omega)
  obtain ⟨h₂,h₃⟩ := hm i hi
  simp only [height,w.initial,Int.cast_zero,Nat.cast_zero,zero_mul,sub_zero] at h₀ h₁
  unfold height at h₂ h₃
  have ha := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hx.1
  have hb := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) i) hx.2
  have hl : (-1:ℤ) < z i := by exact_mod_cast (show (-1:ℝ) < z i by linarith)
  have hu : z i < (i:ℤ)+1 := by exact_mod_cast (show (z i:ℝ) < i+1 by linarith)
  omega

theorem Word.ext {K : ℕ} {w z : Trace} (hw : Word K w) (hz : Word K z)
    (h : ∀ i ≤ K, w i = z i) : w = z := by
  funext i
  rcases le_or_gt i K with hi|hi
  · exact h i hi
  · rw [hw.tail i hi,hz.tail i hi]

abbrev Code (K : ℕ) := Fin 4 → Fin (K+1) × Fin (K+1)

private def padded (S : Finset ℕ) (j : Fin 4) : ℕ :=
  if h : j.val < S.card then ↑(S.equivFin.symm ⟨j.val,h⟩) else 0

private theorem padded_le {K : ℕ} {S : Finset ℕ} (h : S ⊆ range (K+1)) (j : Fin 4) :
    padded S j ≤ K := by
  unfold padded
  split
  · exact Nat.lt_succ_iff.mp (mem_range.mp (h (Subtype.property _)))
  · exact Nat.zero_le _

private theorem covers {S : Finset ℕ} (h : S.card ≤ 4) {i : ℕ} (hi : i ∈ S) :
    ∃ j : Fin 4, padded S j = i := by
  let m := S.equivFin ⟨i,hi⟩
  refine ⟨⟨m.val,m.isLt.trans_le h⟩,?_⟩
  rw [padded,dif_pos m.isLt]
  exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨i,hi⟩)

theorem encode {K : ℕ} (hk : 0 < K) :
    ∃ f : {z : Trace // Word K z} → Code K, Function.Injective f := by
  choose S hs hc hw using four_positions hk
  let f (z : {z : Trace // Word K z}) (j : Fin 4) : Fin (K+1) × Fin (K+1) :=
    let i := padded (S z.val) j
    have h := padded_le (hs z.val) j
    have hb := z.property.bounds i h
    (⟨i,Nat.lt_succ_of_le h⟩,⟨(z.val i).toNat,by unfold i at *; omega⟩)
  refine ⟨f,?_⟩
  intro z w he
  apply Subtype.ext
  symm
  apply w.property.ext z.property
  obtain ⟨x,y,_,hm⟩ := w.property.model
  apply hw z.val w.val x y hm
  intro i hi
  obtain ⟨j,hj⟩ := covers (hc _) hi
  have h₁ := congrArg (fun a => a.1.val) (congrFun he j)
  have h₂ := congrArg (fun a => a.2.val) (congrFun he j)
  dsimp only [f] at h₁ h₂
  rw [← h₁,hj] at h₂
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp (hs _ hi))
  have hb := z.property.bounds i hi'
  have hb' := w.property.bounds i hi'
  omega

theorem catalog {K : ℕ} (hk : 0 < K) :
    ∃ U : Finset Trace, (∀ z, z ∈ U ↔ Word K z) ∧ U.card ≤ (K+1)^8 := by
  obtain ⟨f,hf⟩ := encode hk
  letI := Fintype.ofInjective f hf
  let U := univ.image (fun z : {z : Trace // Word K z} => z.val)
  refine ⟨U,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨w,_,rfl⟩ := mem_image.mp hz
      exact w.property
    · exact fun hz => mem_image.mpr ⟨⟨z,hz⟩,mem_univ _,rfl⟩
  calc
    U.card ≤ Fintype.card {z : Trace // Word K z} := card_image_le.trans_eq card_univ
    _ ≤ Fintype.card (Code K) := Fintype.card_le_of_injective f hf
    _ = _ := by simp [Code,Fintype.card_fun]; ring

end Mapping
