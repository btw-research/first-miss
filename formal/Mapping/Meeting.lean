import Mathlib.Tactic

/-!
# At most four defining observations

For any finite *proposed* word, including a nonmechanical one, we will find
at most four indices on which agreement forces agreement with the entire
word among digitized straight lines. First balance the greatest rise and
greatest fall by varying the slope.
-/
noncomputable section
namespace Mapping
open Finset

abbrev Trace := ℕ → ℤ

def height (z : Trace) (x : ℝ) (i : ℕ) : ℝ := z i - i*x

def Fits (K : ℕ) (z : Trace) (x y : ℝ) :=
  ∀ i ≤ K, height z x i ≤ y ∧ y < height z x i + 1

def pairs (K : ℕ) := ((range (K+1)) ×ˢ range (K+1)).filter fun p => p.1 < p.2

theorem mem_pairs {K : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs K ↔ p.1 < p.2 ∧ p.2 ≤ K := by
  simp only [pairs,mem_filter,mem_product,mem_range]
  omega

theorem nonempty_pairs {K : ℕ} (h : 0 < K) : (pairs K).Nonempty :=
  ⟨(0,1),mem_pairs.mpr ⟨by decide,h⟩⟩

def rise (z : Trace) (x : ℝ) (p : ℕ × ℕ) :=
  height z x p.2 - height z x p.1

def meet (z : Trace) (p q : ℕ × ℕ) :=
  ((z p.2:ℝ) - z p.1 + ((z q.2:ℝ) - z q.1)) /
    ((p.2:ℝ)-p.1 + ((q.2:ℝ)-q.1))

theorem meet_iff {K : ℕ} (z : Trace) {p q : ℕ × ℕ} (hp : p ∈ pairs K) (hq : q ∈ pairs K) (x : ℝ) :
    (x ≤ meet z p q ↔ 0 ≤ rise z x p + rise z x q) ∧
    (meet z p q ≤ x ↔ rise z x p + rise z x q ≤ 0) := by
  have hp' : (p.1:ℝ) < p.2 := by exact_mod_cast (mem_pairs.mp hp).1
  have hq' : (q.1:ℝ) < q.2 := by exact_mod_cast (mem_pairs.mp hq).1
  have hh : 0 < (p.2:ℝ)-p.1 + ((q.2:ℝ)-q.1) := by linarith
  unfold meet rise height
  rw [le_div_iff₀ hh,div_le_iff₀ hh]
  constructor <;> constructor <;> intro h <;> linarith

/-- The maximal absolute change can be attained in each orientation. -/
theorem meet_extremes {K : ℕ} (hk : 0 < K) (z : Trace) :
    ∃ (x : ℝ) (u v : ℕ × ℕ), u ∈ pairs K ∧ v ∈ pairs K ∧
      rise z x u + rise z x v = 0 ∧
      ∀ p ∈ pairs K, rise z x v ≤ rise z x p ∧ rise z x p ≤ rise z x u := by
  have hs := nonempty_pairs hk
  choose best hb hmin using (fun p => exists_min_image (pairs K) (meet z p) hs)
  obtain ⟨u,hu,hu'⟩ := exists_max_image (pairs K) (fun p => meet z p (best p)) hs
  let x := meet z u (best u)
  have lower (p) (hp : p ∈ pairs K) : 0 ≤ rise z x u + rise z x p :=
    (meet_iff z hu hp x).1.mp (hmin _ _ hp)
  have hv : rise z x u + rise z x (best u) = 0 :=
    le_antisymm ((meet_iff z hu (hb u) x).2.mp le_rfl) (lower _ (hb u))
  refine ⟨x,u,best u,hu,hb u,hv,?_⟩
  intro p hp
  have hh := (meet_iff z hp (hb p) x).2.mp (hu' p hp)
  constructor <;> linarith [lower p hp,lower _ (hb p)]

/-- At slope x the top is first reached at p, the bottom last at q. -/
structure Side (K : ℕ) (z : Trace) (x : ℝ) (p q : ℕ) : Prop where
  before : p < q
  bound : q ≤ K
  top : ∀ i ≤ K, height z x i ≤ height z x p
  bottom : ∀ i ≤ K, height z x q ≤ height z x i
  first : ∀ i < p, height z x i < height z x p
  last : ∀ i ≤ K, q < i → height z x q < height z x i

theorem select_side {K a b : ℕ} {z : Trace} {x : ℝ} (hab : a < b) (hb : b ≤ K)
    (h : ∀ i ≤ K, ∀ j ≤ K,
      height z x i - height z x j ≤ height z x a - height z x b) :
    ∃ p q, Side K z x p q := by
  let hi := (range (K+1)).filter fun i => height z x i = height z x a
  let lo := (range (K+1)).filter fun i => height z x i = height z x b
  have ha : a ∈ hi := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  have hb' : b ∈ lo := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  have ha' := hab.le.trans hb
  obtain ⟨p,hp,hp'⟩ := exists_min_image hi id ⟨a,ha⟩
  obtain ⟨q,hq,hq'⟩ := exists_max_image lo id ⟨b,hb'⟩
  have hp₁ : p ≤ a := hp' a ha
  have hq₁ : b ≤ q := hq' b hb'
  have he := (mem_filter.mp hp).2
  have hf := (mem_filter.mp hq).2
  have hg := mem_range.mp (mem_filter.mp hq).1
  have top (i) (hi : i ≤ K) := h i hi b hb
  have bot (i) (hi : i ≤ K) := h a ha' i hi
  refine ⟨p,q,⟨by omega,by omega,?_,?_,?_,?_⟩⟩
  · intro i hi; linarith [top i hi]
  · intro i hi; linarith [bot i hi]
  · intro i hi
    by_contra! hn
    have : p ≤ i := hp' i (mem_filter.mpr ⟨mem_range.mpr (by omega), by
      linarith [top i (by omega)]⟩)
    omega
  · intro i hi hqi
    by_contra! hn
    have : i ≤ q := hq' i (mem_filter.mpr ⟨mem_range.mpr (by omega), by
      linarith [bot i hi]⟩)
    omega

theorem flipped (z : Trace) (x : ℝ) (i : ℕ) : height (-z) (-x) i = -height z x i := by
  simp [height]; ring

theorem both_sides {K : ℕ} (hk : 0 < K) (z : Trace) :
    ∃ x p q s t, Side K z x p q ∧ Side K (-z) (-x) s t := by
  obtain ⟨x,u,v,hu,hv,he,h⟩ := meet_extremes hk z
  have hh := (h _ hu).1
  have h₀ (i : ℕ) (hi : i ≤ K) (j : ℕ) (hj : j ≤ K) :
      height z x i - height z x j ≤ rise z x u := by
    rcases lt_trichotomy i j with hi'|hij|hj'
    · have ht := (h (i,j) (mem_pairs.mpr ⟨hi',hj⟩)).1
      change rise z x v ≤ height z x j - height z x i at ht
      linarith
    · rw [hij]; linarith
    · exact (h (j,i) (mem_pairs.mpr ⟨hj',hi⟩)).2
  obtain ⟨p,q,hpq⟩ := select_side (z:=z) (x:=x) (mem_pairs.mp hv).1 (mem_pairs.mp hv).2 (by
    intro i hi j hj
    have hh' := h₀ i hi j hj
    unfold rise at he hh'
    linarith)
  obtain ⟨s,t,hst⟩ := select_side (z:=-z) (x:=-x) (mem_pairs.mp hu).1 (mem_pairs.mp hu).2 (by
    intro i hi j hj
    simp only [flipped]
    have hh' := h₀ j hj i hi
    unfold rise at hh'
    linarith)
  exact ⟨x,p,q,s,t,hpq,hst⟩

end Mapping
