module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Unit

/-!
# A vanishing spin-one square makes the current silent above a plane

The averaged bond is bounded from below by the kernel near one triple of
points and from above by the radial norm of the pair of windows. Both
sides carry the same power of the small length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension_conformal)
open Stress.Fixed.Gap.Screen.Flow (array_apply card_ge)
open Current.Lattice.Bound (IsLimit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c δ s m : ℝ} {ρ a b : Spacing}
    {α : ℕ → Spacing} {f g : RealTest} {G : Mixed} {x₀ y₀ : Point 2} {i : Fin 3}

/-- The averaged bond is a sum of single responses. -/
theorem response_sum (hS : IsRawField S) (z : Spacing → Spacing) (h : b.val = ρ.val * a.val)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (i : Fin 3) :
    ((z b).val / (z a).val * ρ.val ^ 3) ^ 2 *
      response ν S z (crossed (Scaling.Dilation.probe ρ f) (Scaling.Dilation.probe ρ g)) a i =
      (cubeSize a : ℝ)⁻¹ * b.val ^ 2 *
        ∑ x ∈ box (cubeSize a), single ν S z b f g i (below (depth a) + x) := by
  have hb : b.val ≠ 0 := ne_of_gt b.property
  have hc : Continuous fun σ => crossed f g (sampled z S b σ) :=
    ((sampled_continuous hS z b 0 hf).mul (sampled_continuous hS z b 1 hg)).sub
      ((sampled_continuous hS z b 1 hf).mul (sampled_continuous hS z b 0 hg))
  have hi (p : Site) : Integrable (fun σ => b.val⁻¹ ^ 2 * Current.bond betaChi i p σ *
      crossed f g (sampled z S b σ)) ν.toMeasure :=
    ((continuous_const.mul (bond_continuous i p)).mul hc).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp (σ : SpinConfiguration 2) : place (depth a) (bondSum (cubeSize a) i) σ =
      (cubeSize a : ℝ)⁻¹ * ∑ x ∈ box (cubeSize a), Current.bond betaChi i (below (depth a) + x) σ := by
    rw [place, bondSum, Pi.smul_apply, smul_eq_mul, array_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Current.bond, StatisticalMechanics.Stiffness.current,
      QFTInfra.LatticeMaximalCorrelation.translate, add_assoc]
  rw [response, ← integral_const_mul]
  unfold single
  rw [← integral_finsetSum _ fun x _ => hi _, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [hp, mul_left_comm, ← crossed_zoom hS z h, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp

theorem inside_near (hρ : 3 * ρ.val ≤ δ) (h : b.val = ρ.val * a.val) {x : Site}
    (hx : x ∈ box (cubeSize a)) :
    location b (below (depth a) + x) ∈ Metric.closedBall (0 : Point 2) δ := by
  have hρ₀ : 0 < ρ.val := ρ.property
  have ha : 0 < a.val := a.property
  have hd := (depth_mul a).1
  have hs := cubeSize_mul a
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
  intro j
  have h₁ : |((below (depth a) + x) j : ℝ)| ≤ depth a + cubeSize a := by
    have h₂ : |(x j : ℝ)| ≤ cubeSize a := by
      have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx j)
      exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have h₃ : |(below (depth a) j : ℝ)| ≤ depth a := by
      by_cases hj : j = 0
      · subst j
        simp [below]
      · simp [below, hj]
    rw [Pi.add_apply, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add h₃ h₂)
  change |b.val * ((below (depth a) + x) j : ℝ)| ≤ δ
  rw [abs_mul, abs_of_pos b.property, h]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  have h₄ : a.val * (depth a + cubeSize a : ℝ) ≤ 3 := by linarith
  calc
    ρ.val * a.val * (depth a + cubeSize a : ℝ) = ρ.val * (a.val * (depth a + cubeSize a)) := by ring
    _ ≤ ρ.val * 3 := mul_le_mul_of_nonneg_left h₄ hρ₀.le
    _ ≤ δ := by linarith

/-- The lower bound for the averaged bond, with the square of the length. -/
theorem response_lower (hS : IsRawField S) (h : b.val = ρ.val * a.val) (ha : a.val ≤ 1 / 48)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (hs : |s| = 1) (hm : 0 ≤ m)
    (hl : ∀ x ∈ box (cubeSize a), m ≤ s * single ν S z b f g i (below (depth a) + x)) :
    (ρ.val / 48) ^ 2 * m ≤ ((z b).val / (z a).val * ρ.val ^ 3) ^ 2 *
      |response ν S z (crossed (Scaling.Dilation.probe ρ f) (Scaling.Dilation.probe ρ g)) a i| := by
  have hρ₀ : 0 < ρ.val := ρ.property
  have ha₀ : 0 < a.val := a.property
  have hr : 1 / 48 ≤ a.val * (cubeSize a : ℝ) := by
    have h₁ : 1 / (24 * a.val) < (cubeSize a : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₂ := mul_lt_mul_of_pos_left h₁ ha₀
    have h₃ : a.val * (1 / (24 * a.val)) = 1 / 24 := by field_simp
    rw [h₃] at h₂
    linarith
  have hr₀ : 0 < (cubeSize a : ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hr) ha₀.le
  have h₁ : (cubeSize a : ℝ) ^ 3 * m ≤
      s * ∑ x ∈ box (cubeSize a), single ν S z b f g i (below (depth a) + x) := by
    rw [Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (card_ge (cubeSize a)) hm).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hl
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (cubeSize a : ℝ)⁻¹ * b.val ^ 2 by positivity)
  have h₃ : (cubeSize a : ℝ)⁻¹ * b.val ^ 2 * ((cubeSize a : ℝ) ^ 3 * m) =
      (ρ.val * (a.val * cubeSize a)) ^ 2 * m := by
    rw [h]
    field_simp
  rw [h₃] at h₂
  have h₄ : (ρ.val / 48) ^ 2 * m ≤ (ρ.val * (a.val * cubeSize a)) ^ 2 * m := by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hm
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hr hρ₀.le
  refine h₄.trans (h₂.trans ?_)
  rw [← abs_of_nonneg (sq_nonneg ((z b).val / (z a).val * ρ.val ^ 3)), ← abs_mul,
    response_sum hS z h hf hg]
  refine (le_abs_self _).trans_eq ?_
  rw [mul_left_comm, abs_mul s, hs, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
