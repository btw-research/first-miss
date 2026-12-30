import Mapping.Boundary

/-! An extra contact at the middle slope excludes both outer exceptions. -/
noncomputable section
namespace Mapping

variable {K p q s t : ℕ} {z : Trace} {x : ℝ}

theorem Side.period (h : Side K z x p q)
    (hw : height z x p - height z x q < 1) {a b : ℕ}
    (he : height z x a = height z x b)
    {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) (hij : i+b = j+a) :
    height z x i = height z x j := by
  have hx : (i:ℝ)+b = j+a := by exact_mod_cast hij
  have he' : height z x i - height z x j = ↑(z i-z j + (z b-z a)) := by
    unfold height at he ⊢
    push_cast
    linear_combination he - x*hx
  have hb' : |height z x i-height z x j| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [h.top i hi,h.top j hj,h.bottom i hi,h.bottom j hj]
  rw [he',abs_lt] at hb'
  have h₁ : -1 < z i-z j+(z b-z a) := by exact_mod_cast hb'.1
  have h₂ : z i-z j+(z b-z a) < 1 := by exact_mod_cast hb'.2
  rw [show z i-z j+(z b-z a)=0 by omega,Int.cast_zero] at he'
  linarith

theorem Side.margin (h : Side K z x p q)
    (hw : height z x p - height z x q < 1) {a b : ℕ}
    (hab : a < b) (he : height z x a = height z x b) : p+a < b ∧ K+a < q+b := by
  have hp := h.before
  have hq := h.bound
  constructor
  · by_contra! hh
    have ht := h.period hw he (i:=p+a-b) (j:=p) (by omega) (by omega) (by omega)
    exact (h.first (p+a-b) (by omega)).ne ht
  · by_contra! hh
    have ht := h.period hw he (i:=q) (j:=q+b-a) (by omega) (by omega) (by omega)
    exact (h.last (q+b-a) (by omega) (by omega)).ne ht

theorem opposite (h : Side K z x p q) (g : Side K (-z) (-x) s t) :
    height z x p = height z x t ∧ height z x q = height z x s := by
  have hp := h.before
  have hq := h.bound
  have hs := g.before
  have ht := g.bound
  have hu := g.bottom p (by omega)
  have hv := g.top q hq
  simp only [flipped] at hu hv
  exact ⟨le_antisymm (by linarith) (h.top t ht),
    le_antisymm (h.bottom s (by omega)) (by linarith)⟩

theorem extra_top (h : Side K z x p q) (g : Side K (-z) (-x) s t)
    (hw : height z x p - height z x q < 1) {i : ℕ} (hi : i ≤ K)
    (he : height z x i = height z x p) (hip : i ≠ p) (hit : i ≠ t) :
    Wide K p q ∧ Wide K s t := by
  have hv := (opposite h g).1
  have he' := he.trans hv
  have hw' : height (-z) (-x) s - height (-z) (-x) t < 1 := by
    simp only [flipped]
    linarith [(opposite h g).2]
  have ho : p < i := by
    by_contra! hh
    exact (h.first _ (lt_of_le_of_ne hh hip)).ne he
  have hu : i < t := by
    by_contra! hh
    have ht := g.last i hi (by omega)
    simp only [flipped] at ht
    linarith
  have h₁ := h.margin hw ho he.symm
  have h₂ := h.margin hw hu he'
  have h₃ := g.margin hw' ho (by simp only [flipped,he])
  have h₄ := g.margin hw' hu (by simp only [flipped,he'])
  have ht := g.bound
  unfold Wide
  omega

theorem extra_contact (h : Side K z x p q) (g : Side K (-z) (-x) s t)
    (hw : height z x p - height z x q < 1) {i : ℕ} (hi : i ≤ K)
    (hc : height z x i = height z x p ∨ height z x i = height z x q)
    (hip : i ≠ p) (hiq : i ≠ q) (his : i ≠ s) (hit : i ≠ t) :
    Wide K p q ∧ Wide K s t := by
  rcases hc with hp|hq
  · exact extra_top h g hw hi hp hip hit
  have h' : Side K (- -z) (- -x) p q := by simpa
  have hw' : height (-z) (-x) s - height (-z) (-x) t < 1 := by
    simp only [flipped]
    linarith [(opposite h g).1,(opposite h g).2]
  have he : height (-z) (-x) i = height (-z) (-x) s := by
    simp only [flipped,hq,(opposite h g).2]
  exact (extra_top g h' hw' hi he his hiq).symm

end Mapping
