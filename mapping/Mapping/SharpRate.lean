import Mapping.Split

/-! A sharp horizon for rate identification and a decision-tree lower bound. -/
noncomputable section
namespace Mapping
open Finset
open scoped Classical

def Tree.outputs : Tree → Finset Trace
  | .leaf w => {w}
  | .ask _ a b => a.outputs ∪ b.outputs

theorem Tree.cover (z : Trace) (t : Tree) : t.run z ∈ t.outputs := by
  induction t with
  | leaf => simp [Tree.run,Tree.outputs]
  | ask i a b ha hb =>
    simp only [Tree.run,Tree.outputs]
    split
    · exact mem_union_right _ hb
    · exact mem_union_left _ ha

theorem Tree.size (t : Tree) : t.outputs.card ≤ 2^t.depth := by
  induction t with
  | leaf => simp [Tree.outputs,Tree.depth]
  | ask i a b ha hb =>
    simp only [Tree.outputs,Tree.depth,pow_succ]
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left a.depth b.depth)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right a.depth b.depth)
    have h₃ := card_union_le a.outputs b.outputs
    omega

def sampled (K : ℕ) (x y : ℝ) : Trace := fun i => if i ≤ K then ⌊y+i*x⌋ else 0

theorem sampled_good (K : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Ico (0:ℝ) 1) : Word K (sampled K x y) := by
  have he : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr hy
  refine ⟨by simp [sampled,he],fun i hi => if_neg (not_le_of_gt hi),x,y,hx,?_⟩
  intro i hi
  unfold height sampled
  rw [if_pos hi]
  constructor <;> linarith [Int.floor_le (y+i*x),Int.lt_floor_add_one (y+i*x)]

theorem plan_for_lines {K d : ℕ} (hk : 0 < K) (hd : K+1 ≤ 2^d) :
    ∃ t : Tree, t.last ≤ K ∧ t.depth ≤ 37*d+1 ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Ico (0:ℝ) 1,
        ∀ i ≤ K, t.run (sampled K x y) i = ⌊y+i*x⌋ := by
  obtain ⟨t,h₁,h₂,h₃⟩ := logarithmic hk hd
  refine ⟨t,h₁,h₂,?_⟩
  intro x hx y hy i hi
  rw [h₃ _ (sampled_good K hx hy),sampled,if_pos hi]

theorem lower {K : ℕ} (hk : 0 < K) (t : Tree)
    (h : ∀ z : Trace, Word K z → t.run z = z) : K+1 ≤ 2^t.depth := by
  let f (i : ℕ) := sampled K ((i:ℝ)/K) 0
  have hq : (0:ℝ) < K := by exact_mod_cast hk
  have he (i : ℕ) : f i K = i := by
    simp [f,sampled,mul_div_cancel₀ _ hq.ne']
  rw [← card_range (K+1)]
  refine (card_le_card_of_injOn f (t:=t.outputs) ?_ ?_).trans t.size
  · intro i hi
    have hv : (i:ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hh : Word K (f i) :=
      sampled_good K ⟨by positivity,(div_le_one hq).mpr hv⟩ ⟨le_rfl,by norm_num⟩
    exact h _ hh ▸ t.cover (f i)
  intro i _ j _ hij
  have h₀ := congrFun hij K
  rw [he,he] at h₀
  exact_mod_cast h₀

theorem periodic_rise {K q : ℕ} {z : Trace} {x y : ℝ} {p : ℤ}
    (hz : Fits K z x y) (hx : (q:ℝ)*x = p) (i : ℕ) (hi : i+q ≤ K) :
    z (i+q) = z i + p := by
  have ha := hz i (by omega)
  have hb := hz (i+q) hi
  simp only [height,Nat.cast_add] at ha hb
  have h₁ : z (i+q) < z i+p+1 := by
    exact_mod_cast (show (z (i+q):ℝ) < z i+(p:ℝ)+1 by linarith [hb.1,ha.2])
  have h₂ : z i+p < z (i+q)+1 := by
    exact_mod_cast (show (z i:ℝ)+p < (z (i+q):ℝ)+1 by linarith [ha.1,hb.2])
  omega

/-- Summing the same word in the two orders gives the cross product. -/
theorem rates_agree {K q b : ℕ} {z : Trace} {x y u v : ℝ} {p a : ℤ}
    (hx : Fits K z x y) (hu : Fits K z u v)
    (hq : (q:ℝ)*x = p) (hb : (b:ℝ)*u = a)
    (ql : 0 < q) (bl : 0 < b) (hk : q+b ≤ K+1) : x = u := by
  have e (l m : ℕ) (c : ℤ) (hs : ∀ i < m, z (i+l) = z i+c) :
      ∑ i ∈ range (l+m), z i = (∑ i ∈ range l, z i)+(∑ i ∈ range m, z i)+m*c := by
    rw [sum_range_add]
    have he : ∑ i ∈ range m, z (l+i) = ∑ i ∈ range m, (z i+c) :=
      sum_congr rfl fun i hi => by rw [Nat.add_comm,hs _ (mem_range.mp hi)]
    rw [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_assoc]
  have h₁ := e q b p (fun i hi => periodic_rise hx hq i (by omega))
  have h₂ := e b q a (fun i hi => periodic_rise hu hb i (by omega))
  rw [Nat.add_comm b q] at h₂
  have he : (b:ℝ)*p = (q:ℝ)*a := by exact_mod_cast (show (b:ℤ)*p = (q:ℤ)*a by linarith)
  rw [← hq,← hb] at he
  apply mul_left_cancel₀ (show (b:ℝ)*q ≠ 0 by positivity)
  linarith

/-- For denominators at most D ≥ 2, index 2D−2 suffices uniformly. -/
theorem unique_rate {D K q b : ℕ} {z : Trace} {x y u v : ℝ} {p a : ℤ}
    (hD : 2 ≤ D) (hk : 2*D ≤ K+2)
    (hx : Fits K z x y) (hu : Fits K z u v)
    (hq : (q:ℝ)*x = p) (hb : (b:ℝ)*u = a)
    (ql : 0 < q) (qu : q ≤ D) (bl : 0 < b) (bu : b ≤ D) : x = u := by
  by_cases e : q = b
  · subst b
    have h₁ := periodic_rise hx hq 0 (by omega)
    have h₂ := periodic_rise hu hb 0 (by omega)
    have : p = a := by omega
    apply mul_left_cancel₀ (show (q:ℝ) ≠ 0 by positivity)
    rw [hq,hb,this]
  exact rates_agree hx hu hq hb ql bl (by omega)

/-- One fewer observation leaves two distinct rates with exactly the
same integer outputs, even before reducing the observations modulo two. -/
theorem sharp_rate {D : ℕ} (hd : 2 ≤ D) :
    let K := 2*D-3
    ∃ z : Trace, Word K z ∧
      Fits K z (1/(D:ℝ)) (1/(D:ℝ)) ∧ Fits K z (1/((D:ℝ)-1)) 0 ∧
      1/(D:ℝ) < 1/((D:ℝ)-1) := by
  intro K
  have hD : (2:ℝ) ≤ D := by exact_mod_cast hd
  have h₁ : (0:ℝ) < D := by linarith
  have h₂ : (0:ℝ) < D-1 := by linarith
  let z : Trace := fun i => if i ≤ K ∧ D ≤ i+1 then 1 else 0
  have h (i : ℕ) (hi : i ≤ K) :
      (height z (1/D) i ≤ 1/(D:ℝ) ∧ 1/(D:ℝ) < height z (1/D) i+1) ∧
      (height z (1/((D:ℝ)-1)) i ≤ 0 ∧ 0 < height z (1/((D:ℝ)-1)) i+1) := by
    have hn : (i:ℝ)+3 ≤ 2*D := by exact_mod_cast (show i+3 ≤ 2*D by unfold K at *; omega)
    have hn' := Nat.cast_nonneg (α:=ℝ) i
    have hpos (t : ℝ) (ht : 0 < t) (a : ℝ) (c : ℝ)
        (hl : c*t ≤ a+i) (hu : a+i < (c+1)*t) :
        c - (i:ℝ)*(1/t) ≤ a/t ∧ a/t < c-(i:ℝ)*(1/t)+1 := by
      rw [← mul_div_assoc,mul_one,sub_le_iff_le_add,← add_div,le_div_iff₀ ht]
      constructor
      · exact hl
      · rw [show c-(i:ℝ)/t+1=c+1-i/t by ring,lt_sub_iff_add_lt,← add_div,div_lt_iff₀ ht]
        exact hu
    simp only [height,z,hi,true_and]
    by_cases hi' : D ≤ i+1
    · have ha : (D:ℝ) ≤ i+1 := by exact_mod_cast hi'
      rw [if_pos hi',Int.cast_one]
      constructor
      · apply hpos _ h₁ 1 <;> linarith
      · rw [← zero_div ((D:ℝ)-1)]
        apply hpos _ h₂ 0 <;> try simp only [zero_div]
        all_goals linarith
    · have ha : (i:ℝ)+1 < D := by exact_mod_cast (lt_of_not_ge hi')
      rw [if_neg hi',Int.cast_zero]
      constructor
      · apply hpos _ h₁ 1 <;> linarith
      · rw [← zero_div ((D:ℝ)-1)]
        apply hpos _ h₂ 0 <;> try simp only [zero_div]
        all_goals linarith
  have hm : Fits K z (1/(D:ℝ)) (1/(D:ℝ)) := fun i hi => (h i hi).1
  refine ⟨z,⟨if_neg (by omega),fun i hi => if_neg (by omega),
    1/(D:ℝ),1/(D:ℝ),⟨by positivity,(div_le_one h₁).mpr (by linarith)⟩,hm⟩,
    hm,fun i hi => (h i hi).2,?_⟩
  exact one_div_lt_one_div_of_lt h₂ (by linarith)

end Mapping
