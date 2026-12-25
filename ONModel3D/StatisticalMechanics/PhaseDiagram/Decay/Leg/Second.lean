module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Shortfall
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Input

/-! The second arm mass of an outer window has the size of the second charge,
reconnect/backward.md (6). The window has bounded density, hence it does not see the
shortfall of the three-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open Filter MeasureTheory
open Duration (Window two unit arm windowed windowed_unit)
open Growth (triple)
open Threshold (BoundaryState)
open Combine (IsShell)
open Chain (mean Positive Null Expansion Regular IsFree)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The second arm mass in terms of the three-point function. -/
theorem arm_two (w : Window) {B : Finset Site} (hB : w.support ⊆ B) :
    arm i j ν w 2 = (∑ p ∈ B ×ˢ B, w p.1 * w p.2 * triple i j ν 0 p.1 p.2) / 2 := by
  have h1 (x : Site) : windowed i j ν {unit 0,unit 0} {unit x,w} =
      ∑ y ∈ B, w y * triple i j ν 0 x y := by
    rw [Multiset.pair_comm (unit x) w,Multiset.insert_eq_cons w,windowed_negative]
    refine (Finsupp.sum_of_support_subset w hB
      (fun y c => c * windowed i j ν {unit 0,unit 0} (unit y ::ₘ {unit x}))
      fun _ _ => zero_mul _).trans (Finset.sum_congr rfl fun y _ => ?_)
    have h2 := windowed_unit i j ν {0,0} {x,y}
    simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton] at h2
    rw [← Multiset.insert_eq_cons (unit y),Multiset.pair_comm (unit y) (unit x)]
    simp only [triple,Multiset.insert_eq_cons,← h2]
  have h3 : windowed i j ν {unit 0,unit 0} {w,w} =
      ∑ x ∈ B, w x * windowed i j ν {unit 0,unit 0} {unit x,w} := by
    conv_lhs => rw [Multiset.insert_eq_cons w {w},windowed_negative]
    exact Finsupp.sum_of_support_subset _ hB _ fun _ _ => zero_mul _
  have h4 : arm i j ν w 2 = windowed i j ν {unit 0,unit 0} {w,w} / 2 := by
    rw [arm,Duration.row,Multiset.replicate_zero,zero_add]
    norm_num [Multiset.replicate_succ]
  rw [h4,h3,Finset.sum_product]
  simp only [h1,Finset.mul_sum,mul_assoc]

/-- reconnect/backward.md (6), the lower half with some positive constant. -/
theorem second_lower (h : BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν)
    {a : ℝ} (ha : 0 < a) (b C : ℝ) : ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ R : ℕ in atTop, ∀ w,
      IsShell i j ν a b C R w → θ * (double i j ν R / axial i j ν R) ≤ arm i j ν w 2 := by
  obtain ⟨κ,hκ,hsmall⟩ := shortfall_small h hij hr hn he hp ⌈b⌉₊
  let K := a⁻¹ + 1
  let D := |C| + 1
  have hK : 0 < K := by positivity
  have hD : 0 < D := by positivity
  let η := κ / (2 * K ^ 2 * D ^ 2)
  refine ⟨κ / (4 * K ^ 2),by positivity,?_⟩
  filter_upwards [hsmall η (by positivity),hf.newton a b 1 ha one_pos,eventually_ge_atTop 1]
    with R h1 h2 hR w hw
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hg := Growth.axial_pos h hij R
  have hb := Growth.double_pos h hij R
  set g := axial i j ν R
  set B := box (⌈b⌉₊ * R)
  have hB : w.support ⊆ B := fun x hx => by
    have h3 := (hw.support x (Finsupp.mem_support_iff.mp hx)).2
    rw [← QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le]
    have h4 := (Tensor.radius_le_norm hR x).trans
      (mul_le_mul_of_nonneg_right (h3.trans (Nat.le_ceil b)) hR'.le)
    exact_mod_cast h4
  -- the total mass of the window
  have hmass : 1 ≤ K * g * ∑ x ∈ B, w x := by
    rw [← hw.unit,Combine.two_origin h.stationary hB,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : w x = 0
    · simp [hx]
    · obtain ⟨h3,h4⟩ := hw.support x hx
      have h5 := (abs_le.mp (h2 x h3 h4)).2
      have h6 : ‖Tensor.point R x‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha h3
      have h7 : charge i j 1 ν x ≤ K * g := (div_le_iff₀ hg).mp (by simp only [K]; linarith)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h7 (hw.nonneg x)
  have hheight (x : Site) : w x ≤ D / ((R:ℝ)^3 * g) := (hw.height x).trans
    (div_le_div_of_nonneg_right ((le_abs_self C).trans (by simp only [D]; linarith))
      (by positivity))
  have hloss : ∑ p ∈ B ×ˢ B, w p.1 * w p.2 * shortfall i j ν κ R p.1 p.2 ≤ D ^ 2 * η / g ^ 2 := by
    calc _ ≤ ∑ p ∈ B ×ˢ B, (D / ((R:ℝ)^3 * g)) ^ 2 * shortfall i j ν κ R p.1 p.2 :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (by
            rw [sq]
            exact mul_le_mul (hheight _) (hheight _) (hw.nonneg _) (by positivity))
              (le_max_left _ _)
      _ ≤ (D / ((R:ℝ)^3 * g)) ^ 2 * (η * (R:ℝ)^6) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have hgain : κ / (K ^ 2 * g ^ 2) ≤ ∑ p ∈ B ×ˢ B, w p.1 * w p.2 * κ := by
    rw [← Finset.sum_mul,Finset.sum_product]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    rw [← sq,div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ hκ.le
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1:ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (K * g * ∑ x ∈ B, w x) ^ 2 := pow_le_pow_left₀ zero_le_one hmass 2
      _ = _ := by ring
  have hsum : κ / (2 * K ^ 2 * g ^ 2) ≤ ∑ p ∈ B ×ˢ B, w p.1 * w p.2 *
      mean i j ν R [.site true p.1,.site true p.2,.pole false 0] := by
    have h3 : ∑ p ∈ B ×ˢ B, w p.1 * w p.2 * κ -
        ∑ p ∈ B ×ˢ B, w p.1 * w p.2 * shortfall i j ν κ R p.1 p.2 ≤ ∑ p ∈ B ×ˢ B,
          w p.1 * w p.2 * mean i j ν R [.site true p.1,.site true p.2,.pole false 0] := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw.nonneg _) (hw.nonneg _))
      have := le_max_right 0 (κ - mean i j ν R [.site true p.1,.site true p.2,.pole false 0])
      rw [shortfall]
      linarith
    have h4 : κ / (2 * K ^ 2 * g ^ 2) = κ / (K ^ 2 * g ^ 2) - D ^ 2 * η / g ^ 2 := by
      simp only [η]
      field_simp
      ring
    linarith
  rw [arm_two w hB]
  have h3 : ∑ p ∈ B ×ˢ B, w p.1 * w p.2 * triple i j ν 0 p.1 p.2 = double i j ν R * g *
      ∑ p ∈ B ×ˢ B, w p.1 * w p.2 *
        mean i j ν R [.site true p.1,.site true p.2,.pole false 0] := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Chain.mean_triple h hij]
    change _ = double i j ν R * g *
      (w p.1 * w p.2 * (triple i j ν 0 p.1 p.2 / (double i j ν R * g)))
    field_simp
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left hsum (mul_pos hb hg).le
  have h5 : κ / (4 * K ^ 2) * (double i j ν R / g) =
      double i j ν R * g * (κ / (2 * K ^ 2 * g ^ 2)) / 2 := by
    field_simp
    ring
  rw [h5]
  exact div_le_div_of_nonneg_right h4 two_pos.le

/-- The second arm mass at two radii with almost equal second charges. -/
theorem second_arm (h : BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν)
    {a : ℝ} (ha : 0 < a) (b C : ℝ) : ∃ θ : ℝ, 0 < θ ∧ Backward.Paired i j ν fun m n => ∀ w,
      IsShell i j ν a b C (2 ^ n) w → θ * Ratio.relative i j ν m ≤ arm i j ν w 2 := by
  obtain ⟨θ,hθ,hw⟩ := second_lower h hij hf hr hn he hp ha b C
  have ht : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (ht.eventually hw)
  refine ⟨θ / 2,half_pos hθ,1 / 2,by norm_num,1,one_pos,0,n₀,fun m hm n hmn _ hu w hs => ?_⟩
  refine le_trans ?_ (hn₀ n (by omega) w hs)
  have hpos (k : ℕ) : 0 < Ratio.relative i j ν k := div_pos (Growth.double_pos h hij _)
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))
  have h1 : 1 / 2 * Ratio.relative i j ν m ≤ Ratio.relative i j ν n :=
    (le_div_iff₀ (hpos m)).mp (by linarith [(abs_le.mp hu).1])
  have h2 : double i j ν (2 ^ n) / axial i j ν (2 ^ n) = √2 * Ratio.relative i j ν n := by
    have := (Growth.axial_pos h hij (2 ^ n)).ne'
    rw [Ratio.relative]
    field_simp
  have h3 : Ratio.relative i j ν n ≤ √2 * Ratio.relative i j ν n :=
    le_mul_of_one_le_left (hpos n).le (Real.one_le_sqrt.mpr one_le_two)
  rw [h2]
  calc θ / 2 * Ratio.relative i j ν m = θ * (1 / 2 * Ratio.relative i j ν m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h3) hθ.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
