import Mapping.Pins

/-!
# When a checked grid leaves the model

This file uses Mapping's real-valued definitions. It does not assume a
floating-point semantics or a specification of a video processor. The
measured IDs in experiments/grid.py are input data. The concrete 61-output
statements use frame zero as their absolute origin.
-/

noncomputable section

namespace Mapping.Grid

def absolute : Trace := fun _ => 0

/-- Rounding the rational grid 11i/10 to nearest with even ties. -/
def ideal : Trace := fun i =>
  let x : ℤ := 11 * i
  let q := x / 10
  if x % 10 < 5 ∨ (x % 10 = 5 ∧ q % 2 = 0) then q else q+1

/-- The observed discrepancy. The experiment compares all 61 entries with the
actual patches in the optional processor run. -/
def observed : Trace := fun i => if i = 55 then 61 else ideal i

/-- Three full IDs suffice to rule out BOTH affine models, even if the
observer is free to fit a new real-valued slope and intercept. -/
theorem outside {z : Trace} {K : ℕ} (size : 55 ≤ K)
    (a : z 25 = 28) (b : z 35 = 38) (c : z 55 = 61) :
    ¬ Competitor K z absolute := by
  rintro (⟨u, v, h⟩ | ⟨u, v, h⟩)
  · have lo := (h 25 (by omega)).1
    have mid := (h 35 (by omega)).2
    have hi := (h 55 size).1
    norm_num [height, a, b, c] at lo mid hi
    linarith
  · have lo := (h 25 (by omega)).1.1
    have mid := (h 35 (by omega)).1.2
    have hi := (h 55 size).1.1
    have tie : v = height z u 55 := by
      norm_num [height, a, b, c] at lo mid hi ⊢
      linarith
    have even := (h 55 size).2 (Or.inl tie)
    norm_num [absolute, c] at even

set_option maxHeartbeats 900000 in
/-- The candidate really is in the model. In the definition of Band
a vertical shift of 1/2 centers the rounding interval. -/
theorem inside : EvenFit 60 ideal absolute (11/10) (1/2) := by
  intro i hi
  interval_cases i <;>
    norm_num [Rounds, Band, Contact, height, ideal, absolute]

/-- Endpoints and three even markers. Each probe reads a single bit
giving the parity of the source frame ID. -/
def agrees (z : Trace) : Prop :=
  z 0 = 0 ∧ z 60 = 66 ∧ z 5 % 2 = 0 ∧ z 15 % 2 = 0 ∧ z 25 % 2 = 0

private theorem narrow {z : Trace} (hz : Competitor 60 z absolute)
    (m : agrees z) (i : ℕ) (a : 0 < i) (b : i < 60) :
    |60 * z i - i * (66 : ℤ)| ≤ 60 := by
  have h := competitor_chord hz m.1 i a b
  rw [m.2.1] at h
  exact_mod_cast h

/-- Every permitted source matching the five observations gives exactly
the proposed IDs. The three inspected markers are a valid certificate. -/
theorem certificate {z : Trace} (hz : Competitor 60 z absolute) (m : agrees z) :
    ∀ i ≤ 60, z i = ideal i := by
  have p := abs_le.mp (narrow hz m 5 (by decide) (by decide))
  have q := abs_le.mp (narrow hz m 15 (by decide) (by decide))
  have r := abs_le.mp (narrow hz m 25 (by decide) (by decide))
  unfold agrees at m
  norm_num at p q r
  have a : z 5 = 6 := by omega
  have b : z 15 = 16 := by omega
  have c : z 25 = 28 := by omega
  rcases hz with ⟨u, v, h⟩ | ⟨u, v, h⟩
  · have lo := (h 5 (by decide)).1
    have mid := (h 15 (by decide)).2
    have hi := (h 25 (by decide)).1
    norm_num [height, a, b, c] at lo mid hi
    exfalso
    linarith
  · have lo := (h 5 (by decide)).1.1
    have mid := (h 15 (by decide)).1.2
    have hi := (h 25 (by decide)).1.1
    norm_num [height, a, b, c] at lo mid hi
    have hu : u = 11 / 10 := by linarith
    have hv : v = 1 / 2 := by linarith
    rw [hu, hv] at h
    exact even_unique h inside

theorem passes_but_differs :
    agrees observed ∧ observed 55 = 61 ∧ ideal 55 = 60 ∧
    ¬ Competitor 60 observed absolute := by
  refine ⟨?_, rfl, ?_, outside (by decide) ?_ ?_ rfl⟩ <;>
    norm_num [agrees, observed, ideal]

/-- Move the probe at 5 to 55, keeping 15 and 25. -/
def shifted (z : Trace) : Prop :=
  z 0 = 0 ∧ z 60 = 66 ∧ z 15 % 2 = 0 ∧ z 25 % 2 = 0 ∧ z 55 % 2 = 0

/-- A change of probes preserves the ideal certificate and rejects the
recorded extra case. No claim about arbitrary other floating-point grids. -/
theorem repair {z : Trace}
    (hz : Competitor 60 z absolute ∨ (∀ i ≤ 60, z i = observed i)) :
    shifted z ↔ ∀ i ≤ 60, z i = ideal i := by
  constructor
  · intro m
    rcases hz with h|h
    · have ch := competitor_chord h m.1
      have tight (i : ℕ) (lo : 0 < i) (hi : i < 60) :
          -(60 : ℤ) ≤ 60 * z i - i * (66 : ℤ) ∧ 60 * z i - i * (66 : ℤ) ≤ 60 := by
        have x := ch i lo hi
        rw [m.2.1] at x
        exact_mod_cast abs_le.mp x
      have p := tight 15 (by decide) (by decide)
      have q := tight 25 (by decide) (by decide)
      have r := tight 55 (by decide) (by decide)
      unfold shifted at m
      norm_num at p q r
      have a : z 15 = 16 := by omega
      have b : z 25 = 28 := by omega
      have c : z 55 = 60 := by omega
      rcases h with ⟨u, v, hf⟩ | ⟨u, v, hf⟩
      · have lo := (hf 15 (by decide)).2
        have mid := (hf 25 (by decide)).1
        have hi := (hf 55 (by decide)).2
        norm_num [height, a, b, c] at lo mid hi
        exfalso
        linarith
      · have lo := (hf 15 (by decide)).1.2
        have mid := (hf 25 (by decide)).1.1
        have hi := (hf 55 (by decide)).1.2
        norm_num [height, a, b, c] at lo mid hi
        have hu : u = 11 / 10 := by linarith
        have hv : v = 1 / 2 := by linarith
        rw [hu, hv] at hf
        exact even_unique hf inside
    · have e := m.2.2.2.2
      rw [h 55 (by decide)] at e
      norm_num [observed] at e
  · intro h
    unfold shifted
    rw [h 0 (by decide), h 60 (by decide), h 15 (by decide),
      h 25 (by decide), h 55 (by decide)]
    norm_num [ideal]

/-! Two probes cannot do this, even with full IDs. Move the original
line slightly toward a line through the centers of the two chosen cells.
The chosen cells become strict, and endpoints centered on the old line
survive by taking the movement small enough. -/

private theorem through (z : Trace) (i j : ℕ) :
    ∃ a b : ℝ, height z a i + 1 / 2 = b ∧ height z a j + 1 / 2 = b := by
  by_cases h : i = j
  · subst j
    exact ⟨0, _, rfl, rfl⟩
  have h' : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  let a := ((z i : ℝ) - z j) / ((i : ℝ) - j)
  refine ⟨a, height z a i + 1 / 2, rfl, ?_⟩
  dsimp [height, a]
  field_simp
  ring

private theorem small (p q : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ |t * p| < 1/2 ∧ |t * q| < 1/2 := by
  let t := 1 / (4 * (1 + |p| + |q|))
  have ht : 0 < t := by unfold t; positivity
  have he : t * (4 * (1 + |p| + |q|)) = 1 :=
    div_mul_cancel₀ _ (by positivity)
  have hp := mul_nonneg ht.le (abs_nonneg p)
  have hq := mul_nonneg ht.le (abs_nonneg q)
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · linarith
  · rw [abs_mul, abs_of_pos ht]
    linarith
  · rw [abs_mul, abs_of_pos ht]
    linarith

/-- Given any word of closed cells met by an affine line centered at the
two endpoints, a floor sampler with the same endpoint IDs can always
agree at any two additional indices, even if the original line hit ties. -/
theorem two_interpolate {z : Trace} {K : ℕ} {x y : ℝ}
    (hz : ∀ k ≤ K, Band z x y k)
    (first : height z x 0 + 1 / 2 = y) (last : height z x K + 1 / 2 = y)
    (i j : ℕ) (hi : i ≤ K) (hj : j ≤ K) :
    ∃ (w : Trace) (u v : ℝ), Fits K w u v ∧
      w 0 = z 0 ∧ w K = z K ∧ w i = z i ∧ w j = z j := by
  obtain ⟨a,b,ai,aj⟩ := through z i j
  obtain ⟨t,ht,ht',h₀,hK⟩ := small (height z a 0 + 1/2 - b) (height z a K + 1/2 - b)
  let u := (1-t) * x + t * a
  let v := (1-t) * y + t * b
  let w : Trace := fun k => ⌊(k:ℝ)*u + v⌋
  have endpt (k : ℕ) (center : height z x k + 1/2 = y)
      (ok : |t * (height z a k + 1/2 - b)| < 1/2) : w k = z k := by
    have r := congrArg (fun s : ℝ => (1-t) * s) center
    obtain ⟨l,h⟩ := abs_lt.mp ok
    apply Int.floor_eq_iff.mpr
    dsimp [u, v]
    unfold height at l h r
    constructor <;> linarith
  have sample (k : ℕ) (hk : k ≤ K) (ctr : height z a k + 1/2 = b) :
      w k = z k := by
    have r := congrArg (fun s : ℝ => t * s) ctr
    obtain ⟨l,h⟩ := hz k hk
    have l' := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ht'.le)
    have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'.le)
    apply Int.floor_eq_iff.mpr
    dsimp [u, v]
    unfold height at l' h' r
    constructor <;> linarith
  refine ⟨w,u,v,?_,endpt 0 first h₀,endpt K last hK,sample i hi ai,sample j hj aj⟩
  intro k _
  have p := Int.floor_le ((k:ℝ)*u+v)
  have q := Int.lt_floor_add_one ((k:ℝ)*u+v)
  unfold height
  dsimp only [w]
  constructor <;> linarith

/-- The same two readings, including the complete IDs, permit a genuinely
different floor sampler with the correct endpoints. -/
theorem two_fail (i j : ℕ) (hi : i ≤ 60) (hj : j ≤ 60) :
    ∃ (w : Trace) (u v : ℝ), Fits 60 w u v ∧
      w 0 = 0 ∧ w 60 = 66 ∧ w i = ideal i ∧ w j = ideal j ∧
      ¬ (∀ k ≤ 60, w k = ideal k) := by
  obtain ⟨w,u,v,h,first,last,a,b⟩ := two_interpolate (fun k hk => (inside k hk).1)
    (by norm_num [height,ideal]) (by norm_num [height,ideal]) i j hi hj
  refine ⟨w,u,v,h,by simpa [ideal] using first,by simpa [ideal] using last,a,b,?_⟩
  intro he
  have p := (h 5 (by decide)).1
  have q := (h 15 (by decide)).2
  have r := (h 25 (by decide)).1
  norm_num [height, he 5 (by decide), he 15 (by decide), he 25 (by decide), ideal] at p q r
  linarith

/-- For a genuine nearest-even list centered at the endpoints that has
no floor representation, three is both necessary and sufficient. This
uses the pre-existing three-probe upper bound from Mapping.Pins. -/
theorem exact_three {K : ℕ} {x y : ℝ} {z key : Trace} (hk : 0 < K)
    (hz : EvenFit K z key x y) (zero : z 0 = 0)
    (first : height z x 0 + 1 / 2 = y) (last : height z x K + 1 / 2 = y)
    (nf : ¬ FloorWord K z) :
    Batch K z key 3 ∧ ¬ Batch K z key 2 := by
  have center : y = 1/2 := by simpa [height,zero] using first.symm
  have slope : (z K : ℝ) = K*x := by unfold height at last; linarith
  constructor
  · apply three_bits hk zero nf (Or.inr ⟨x,y,hz⟩)
    intro i _ hi
    have hk' : (0 : ℝ) < K := by exact_mod_cast hk
    have t : |height z x i| < 1 := by
      obtain ⟨a,b⟩ := (hz i hi.le).1
      rw [abs_lt]
      constructor <;> linarith
    rw [slope, show (K:ℝ)*z i-i*(K*x) = K*(height z x i) from by unfold height; ring,
        abs_mul, abs_of_pos hk']
    exact (mul_lt_mul_of_pos_left t hk').trans_eq (mul_one _)
  · rintro ⟨J,hJ,hc,cert⟩
    have cover : ∃ i ≤ K, ∃ j ≤ K, ∀ k ∈ J, k = i ∨ k = j := by
      rcases (show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 by omega) with h|h|h
      · refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, ?_⟩
        simp [Finset.card_eq_zero.mp h]
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
        have this := (hJ i (by simp)).2.le
        exact ⟨i,this,i,this,by simp⟩
      · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp h
        exact ⟨i,(hJ i (by simp)).2.le,j,(hJ j (by simp)).2.le,by simp⟩
    obtain ⟨i,hi,j,hj,hs⟩ := cover
    obtain ⟨w,u,v,h,a,b,p,q⟩ := two_interpolate (fun k h => (hz k h).1)
      first last i j hi hj
    have he : ∀ k ≤ K, w k = z k := by
      apply cert w (a.trans zero) b (Or.inl ⟨u,v,h⟩)
      intro k h'
      rcases hs k h' with rfl|rfl
      · simp only [bit,p]
      · simp only [bit,q]
    apply nf
    refine ⟨u,v,fun k h' => ?_⟩
    have hh := h k h'
    simpa only [height,he k h'] using hh

/-- Any three contacts in alternating order work. This permits moving a
probe onto a specified troublesome tie while keeping the same budget.
The assumption on the chord is automatic for the endpoint-centered grids. -/
theorem choose {K p q r : ℕ} {z key : Trace} {x : ℝ}
    (hp : p < q) (hq : q < r) (hr : r ≤ K)
    (zero : z 0 = 0) (hz : Competitor K z key) (ch : Chord K z)
    (same : height z x p = height z x r)
    (opposite : |height z x p - height z x q| = 1) :
    Certifies K z key {p,q,r} := by
  let J : Finset ℕ := {p,q,r}
  have sub : J ⊆ Finset.range (K+1) := by
    intro i hi
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega
  have pins : ∃ y, Pins K z J x y := by
    have card : J.card ≤ 3 := Finset.card_le_three
    have pin (u v : ℝ) (h : ∀ i ∈ J, Band z u v i) : u = x := by
      have a := h p (by simp [J])
      have b := h q (by simp [J])
      have c := h r (by simp [J])
      have pq : (p:ℝ) < q := by exact_mod_cast hp
      have qr : (q:ℝ) < r := by exact_mod_cast hq
      rcases lt_trichotomy u x with lo|eq|hi
      · have d := mul_pos (sub_pos.mpr pq) (sub_pos.mpr lo)
        have e := mul_pos (sub_pos.mpr qr) (sub_pos.mpr lo)
        unfold Band height at a b c
        unfold height at same opposite
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp opposite with bnd|bnd <;> linarith
      · exact eq
      · have d := mul_pos (sub_pos.mpr pq) (sub_pos.mpr hi)
        have e := mul_pos (sub_pos.mpr qr) (sub_pos.mpr hi)
        unfold Band height at a b c
        unfold height at same opposite
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp opposite with bnd|bnd <;> linarith
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp opposite with gap|gap
    · refine ⟨height z x p, sub, card, ?_⟩
      intro u v h
      obtain rfl := pin u v h
      have a := (h p (by simp [J])).1
      have b := (h q (by simp [J])).2
      exact ⟨rfl, by linarith, q, by simp [J], by linarith⟩
    · refine ⟨height z x q, sub, card, ?_⟩
      intro u v h
      obtain rfl := pin u v h
      have a := (h p (by simp [J])).2
      have b := (h q (by simp [J])).1
      exact ⟨rfl, by linarith, p, by simp [J], by linarith⟩
  obtain ⟨y, force⟩ := pins
  intro w hw he hm hb
  apply even_unique _ (force.forces hz (fun _ _ => rfl))
  apply force.forces hm
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (sub hi))
  exact chord_lift ch (competitor_chord hm hw) (zero.trans hw.symm)
    he.symm i hi' (hb i hi)

end Mapping.Grid
