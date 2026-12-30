import Mapping.Catalog

/-! Parity determines every displacement once an endpoint is known.
Extending the known interval uses a half-integral step. -/
noncomputable section
namespace Mapping
open Finset

def bit (z : Trace) (i : ℕ) : Bool := decide (z i % 2 = 1)

theorem same_bit {z w : Trace} {i : ℕ} (h : bit z i = bit w i) :
    z i % 2 = w i % 2 := by
  simp only [bit,decide_eq_decide] at h
  omega

theorem interpolates {K i m : ℕ} {z : Trace} (hz : Word K z)
    (hi : i ≤ m) (hm : m ≤ K) (hp : 0 < m) :
    |(m:ℝ)*z i-i*z m| < m := by
  obtain ⟨x,y,hx,h⟩ := hz.model
  have hy := h 0 (by omega)
  simp only [height,hz.initial,Int.cast_zero,Nat.cast_zero,zero_mul,sub_zero] at hy
  have h₀ : (0:ℝ) < m := by exact_mod_cast hp
  have hm' := h m hm
  have hi' := h i (by omega)
  have he : (m:ℝ)*z i-i*z m = m*height z x i-i*height z x m := by
    unfold height; ring
  rw [he]
  rcases eq_or_lt_of_le hi with heq|hlt
  · rw [heq,sub_self,abs_zero]; exact h₀
  have hh : (i:ℝ) < m := by exact_mod_cast hlt
  have nn := Nat.cast_nonneg (α:=ℝ) i
  rw [abs_lt]
  constructor
  · linarith only [mul_lt_mul_of_pos_left hi'.2 h₀,mul_le_mul_of_nonneg_left hm'.1 nn,
      mul_nonneg (sub_nonneg.mpr hh.le) hy.1]
  · linarith only [mul_le_mul_of_nonneg_left hi'.1 h₀.le,mul_le_mul_of_nonneg_left hm'.2.le nn,
      mul_lt_mul_of_pos_left hy.2 (sub_pos.mpr hh)]

theorem lift {K m i : ℕ} {z w : Trace} (hz : Word K z) (hw : Word K w)
    (he : z m = w m) (hi : i ≤ m) (hm : m ≤ K) (hp : 0 < m)
    (hb : bit z i = bit w i) : z i = w i := by
  have hl := abs_lt.mp (interpolates hz hi hm hp)
  have hr := abs_lt.mp (interpolates hw hi hm hp)
  rw [he] at hl
  have hh : (0:ℝ) < m := by exact_mod_cast hp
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

/-- Dyadic denominators have a half-integral multiple far from zero. -/
theorem half_step (d : ℕ) :
    ∀ m : ℕ, 0 < m → m < 2^d → ∃ (h : ℕ) (a : ℤ),
      2^d ≤ 4*h ∧ 2*h ≤ 2^d ∧ (2:ℝ)*h*m = (2*a+1)*(2:ℝ)^d := by
  induction d with
  | zero =>
    intro m hm hu
    norm_num at hu
    omega
  | succ d ih =>
    intro m hm hu
    rw [pow_succ] at hu
    by_cases ho : m%2=1
    · refine ⟨2^d,(m/2:ℕ),?_,?_,?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega
      · simp only [Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub,Int.cast_one]
        have he : (m:ℝ) = 2*↑(m/2:ℕ)+1 := by
          exact_mod_cast (show m = 2*(m/2)+1 by omega)
        rw [he,pow_succ]
        ring
    obtain ⟨h,a,h₁,h₂,h₃⟩ := ih (m/2) (by omega) (by omega)
    refine ⟨2^d-h,(↑(m/2:ℕ):ℤ)-a-1,?_,?_,?_⟩
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
    · have he : (m:ℝ) = 2*↑(m/2:ℕ) := by exact_mod_cast (show m = 2*(m/2) by omega)
      rw [Nat.cast_sub (by omega : h ≤ 2^d),pow_succ (2:ℝ)]
      simp only [Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub,Int.cast_one]
      rw [he]
      linear_combination -2*h₃

/-- The same step and base work for every word with the same observed rise. -/
theorem block {d : ℕ} {m : ℤ} (hm : 0 ≤ m) (hu : m ≤ (2:ℤ)^d) :
    ∃ (h : ℕ) (a : ℤ), 2^d ≤ 4*h ∧ h ≤ 2^d ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |(2:ℝ)^d*x - m| < 1 →
        a ≤ (h:ℝ)*x ∧ (h:ℝ)*x ≤ (a:ℝ)+1 := by
  have hp : 0 < (2:ℝ)^d := by positivity
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    refine ⟨2^d,0,by omega,le_rfl,?_⟩
    intro x hl _ hx
    push_cast at hx ⊢
    exact ⟨by positivity,by linarith [(abs_lt.mp hx).2]⟩
  rcases eq_or_lt_of_le hu with he|he
  · subst m
    refine ⟨2^d,(2:ℤ)^d-1,by omega,le_rfl,?_⟩
    intro x _ hl hx
    push_cast at hx ⊢
    constructor <;> linarith [(abs_lt.mp hx).1,mul_le_of_le_one_right hp.le hl]
  obtain ⟨h',a,hl,hr,hs⟩ := half_step d m.toNat (by omega)
    (by have : m < (↑(2^d:ℕ):ℤ) := by exact_mod_cast he
        omega)
  have hcast : (m.toNat:ℝ) = m := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hm]
  rw [hcast] at hs
  have hb : 2*(h':ℝ) ≤ (2:ℝ)^d := by exact_mod_cast hr
  refine ⟨h',a,hl,by omega,?_⟩
  intro x _ _ hx
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  have nn : 0 ≤ 2*(h':ℝ) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left h₁.le nn,hb,hs]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left h₂.le nn,hb,hs]

theorem fits_near {K : ℕ} {z : Trace} (hz : Word K z) {x y : ℝ}
    (hf : Fits K z x y) {m : ℕ} (hm : m ≤ K) : |(m:ℝ)*x-z m| < 1 := by
  have ht := hf 0 (by omega)
  have hs := hf m hm
  simp only [height,hz.initial,Int.cast_zero,Nat.cast_zero,zero_mul,sub_zero] at ht
  unfold height at hs
  rw [abs_lt]
  constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

theorem block_step {K : ℕ} {z : Trace} {x y : ℝ} (hf : Fits K z x y)
    {i h : ℕ} {a : ℤ} (hi : i+h ≤ K)
    (hc : a ≤ (h:ℝ)*x ∧ (h:ℝ)*x ≤ (a:ℝ)+1) :
    a ≤ z (i+h)-z i ∧ z (i+h)-z i ≤ a+1 := by
  have hu := hf (i+h) hi
  have hd := hf i (by omega)
  simp only [height,Nat.cast_add] at hu hd
  have h₁ : a-1 < z (i+h)-z i := by
    exact_mod_cast (show (a:ℝ)-1 < z (i+h)-(z i:ℝ) by linarith [hd.1,hu.2,hc.1])
  have h₂ : z (i+h)-z i < a+2 := by
    exact_mod_cast (show (z (i+h):ℝ)-(z i:ℝ) < (a:ℝ)+2 by linarith [hd.2,hu.1,hc.2])
  omega

def positions (k h t : ℕ) := (range (t+1)).image fun i => k-i*h

theorem position_bounds (k h t : ℕ) :
    positions k h t ⊆ range (k+1) ∧ (positions k h t).card ≤ t+1 := by
  refine ⟨?_,card_image_le.trans_eq (card_range _)⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  rw [mem_range]
  omega

theorem extend {K m h : ℕ} {a : ℤ} {z w : Trace} (hz : Word K z) (hw : Word K w)
    (he : z m = w m) (hp : 0 < m) (hm : m ≤ K) (hl : h ≤ m)
    (hz' : ∀ i, i+h ≤ K → a ≤ z (i+h)-z i ∧ z (i+h)-z i ≤ (a:ℤ)+1)
    (hw' : ∀ i, i+h ≤ K → a ≤ w (i+h)-w i ∧ w (i+h)-w i ≤ (a:ℤ)+1) (t : ℕ) :
    ∀ k ≤ K, k ≤ m+t*h → (∀ i ∈ positions k h t, bit z i = bit w i) → z k = w k := by
  induction t with
  | zero =>
    intro k hk hk' hb
    simp only [zero_mul,add_zero] at hk'
    exact lift hz hw he hk' hm hp (hb k (by simp [positions]))
  | succ t ih =>
    intro k hk hk' hb
    have hh : bit z k = bit w k := hb k (mem_image.mpr ⟨0,by simp,by simp⟩)
    by_cases hs : k ≤ m
    · exact lift hz hw he hs hm hp hh
    rw [Nat.succ_mul] at hk'
    have hprev : z (k-h) = w (k-h) := by
      apply ih _ (by omega) (by omega)
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact hb _ (mem_image.mpr ⟨j+1,mem_range.mpr (by rw [mem_range] at hj; omega),
        by rw [Nat.succ_mul]; omega⟩)
    have hh' : k-h+h = k := by omega
    have h₁ := hz' (k-h) (by omega)
    have h₂ := hw' (k-h) (by omega)
    rw [hh'] at h₁ h₂
    have := same_bit hh
    omega

/-- Given the value at 2^d, five further bits suffice for any endpoint
up to twice that far. The same five indices work for all compatible
slopes and phases with this endpoint. -/
theorem five_bits {K d k : ℕ} (hm : 2^d ≤ K) (hk : k ≤ K) (hr : k ≤ 2^(d+1))
    {m : ℤ} (hm' : 0 ≤ m) (hu : m ≤ (↑(2^d:ℕ):ℤ)) :
    ∃ J : Finset ℕ, J ⊆ range (k+1) ∧ J.card ≤ 5 ∧
      ∀ {z w : Trace}, Word K z → Word K w → z (2^d) = m → w (2^d) = m →
      (∀ i ∈ J, bit z i = bit w i) → z k = w k := by
  obtain ⟨h,a,h₁,h₂,h₃⟩ := block (d:=d) hm' (by simpa using hu)
  refine ⟨positions k h 4,(position_bounds k h 4).1,(position_bounds k h 4).2,?_⟩
  have steps {z : Trace} (hz : Word K z) (he : z (2^d) = m) :
      ∀ i, i+h ≤ K → a ≤ z (i+h)-z i ∧ z (i+h)-z i ≤ a+1 := by
    obtain ⟨x,y,hx,hf⟩ := hz.model
    have ht := fits_near hz hf hm
    rw [he] at ht
    have hh := h₃ x hx.1 hx.2 (by simpa using ht)
    exact fun i hi => block_step hf hi hh
  intro z w hz hw ez ew hb
  rw [pow_succ] at hr
  exact extend hz hw (ez.trans ew.symm) (by positivity) hm h₂ (steps hz ez) (steps hw ew)
    4 k hk (by omega) hb

end Mapping
