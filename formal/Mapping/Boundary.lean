import Mapping.Witness

/-!
# Closed inequalities and ties

A missed contact away from the middle slope can occur only at an outer
vertex. If the separation of the two defining indices exceeds both
outside margins, even this possibility disappears.
-/
noncomputable section
namespace Mapping

def Band (z : Trace) (u v : ℝ) (i : ℕ) : Prop :=
  height z u i ≤ v ∧ v ≤ height z u i + 1

def Contact (z : Trace) (u v : ℝ) (i : ℕ) : Prop :=
  v = height z u i ∨ v = height z u i + 1

def Wide (K p q : ℕ) : Prop := p+p < q ∧ K+p < q+q

def Corner (z : Trace) (p q : ℕ) (u v : ℝ) : Prop :=
  v = height z u p ∧ v = height z u q + 1

theorem Corner.unique {z : Trace} {p q : ℕ} (hp : p < q) {u v x y : ℝ}
    (h : Corner z p q u v) (h' : Corner z p q x y) : u = x ∧ v = y := by
  have hc : (p:ℝ) < q := by exact_mod_cast hp
  unfold Corner height at h h'
  have he : u = x := by
    apply mul_left_cancel₀ (show (q:ℝ)-p ≠ 0 by linarith)
    linarith [h.1,h.2,h'.1,h'.2]
  subst x
  exact ⟨rfl,h.1.trans h'.1.symm⟩

variable {K p q : ℕ} {z : Trace} {x u v : ℝ}

theorem Side.closed (h : Side K z x p q) (hx : x ≤ u)
    (ha : height z u p ≤ v) (hb : v ≤ height z u q + 1) :
    ∀ i ≤ K, Band z u v i := by
  have hp := h.before
  have hq := h.bound
  have top : ∀ d : ℕ, ∀ i ≤ K, p ≤ i+d → height z u i ≤ v := by
    intro d
    induction d with
    | zero =>
      intro i hi hh
      have h₀ := h.top i hi
      have h₁ : (p:ℝ) ≤ i := by exact_mod_cast (show p ≤ i by omega)
      unfold height at ha h₀ ⊢
      nlinarith
    | succ d ih =>
      intro i hi hpi
      rcases le_or_gt p i with hl|hl
      · apply ih i hi; omega
      have he := h.step_bound (i:=i) (j:=i+q-p) (by omega) (by omega) (Or.inl hl) u
      linarith only [he,ha,hb,ih (i+q-p) (by omega) (by omega)]
  have bot : ∀ d : ℕ, ∀ i ≤ K, i ≤ q+d → v ≤ height z u i + 1 := by
    intro d
    induction d with
    | zero =>
      intro i hi hh
      have h₀ := h.bottom i hi
      have h₁ : (i:ℝ) ≤ q := by exact_mod_cast (show i ≤ q by omega)
      unfold height at hb h₀ ⊢
      nlinarith
    | succ d ih =>
      intro i hi hqi
      rcases le_or_gt i q with hl|hl
      · apply ih i hi; omega
      have he := h.step_bound (i:=i+p-q) (j:=i) (by omega) hi (Or.inr hl) u
      linarith only [he,ha,hb,ih (i+p-q) (by omega) (by omega)]
  exact fun i hi => ⟨top p i hi (by omega),bot K i hi (by omega)⟩

theorem Side.corner (h : Side K z x p q) (hx : x < u) (ha : height z u p ≤ v)
    (hb : v ≤ height z u q + 1) {i : ℕ} (hi : i ≤ K)
    (hn : i ≠ p) (hn' : i ≠ q) (hc : Contact z u v i) :
    Corner z p q u v ∧ ¬Wide K p q := by
  have hp := h.before
  have hq := h.bound
  have hall := h.closed hx.le ha hb
  have low (j : ℕ) (hj : j ≤ K) (hj' : p < j) : height z u j < v := by
    have he := h.top j hj
    have hjr : (p:ℝ) < j := by exact_mod_cast hj'
    unfold height at ha he ⊢
    nlinarith
  have high (j : ℕ) (hj : j ≤ K) (hj' : j < q) : v < height z u j+1 := by
    have he := h.bottom j hj
    have hjr : (j:ℝ) < q := by exact_mod_cast hj'
    unfold height at hb he ⊢
    nlinarith
  rcases hc with h₀|h₀
  · have hl : i < p := by
      by_contra! hge
      exact (not_le_of_gt (low i hi (by omega))) h₀.le
    have he := h.step_bound (i:=i) (j:=i+q-p) (by omega) (by omega) (Or.inl hl) u
    have hh := (hall (i+q-p) (by omega)).1
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rintro ⟨hgap,_⟩
    linarith only [he,h₀,ha,hb,low (i+q-p) (by omega) (by omega)]
  · have hl : q < i := by
      by_contra! hle
      exact (not_le_of_gt (high i hi (by omega))) h₀.ge
    have he := h.step_bound (i:=i+p-q) (j:=i) (by omega) hi (Or.inr hl) u
    have hh := (hall (i+p-q) (by omega)).2
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rintro ⟨_,hgap⟩
    linarith only [he,h₀,ha,hb,high (i+p-q) (by omega) (by omega)]

theorem flip_band {i : ℕ} : Band (-z) (-u) (1-v) i ↔ Band z u v i := by
  simp only [Band,flipped]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem flip_contact {i : ℕ} : Contact (-z) (-u) (1-v) i ↔ Contact z u v i := by
  simp only [Contact,flipped]
  constructor <;> rintro (a|b)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

end Mapping
