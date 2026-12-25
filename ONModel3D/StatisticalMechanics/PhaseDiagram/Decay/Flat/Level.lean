module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reflected
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record

/-! The variance of a smooth window at the dyadic radii, xy/endpoint.md (5).
Adjacent radii are compared by dilating the test at a fixed mesh. The
logarithm of the ratio is exactly the step of the accumulated loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input)
open QuantumFieldTheory.SpinField.NonGaussian.Budget (dyadicLog logb_two_pow)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The spacing at the radius `2 ^ j`. -/
def mesh (j : ℕ) : Spacing := reciprocal (2 ^ j) (by positivity)

theorem meshRadius_mesh (j : ℕ) : meshRadius (mesh j) = 2 ^ j :=
  meshRadius_reciprocal _ (by positivity)

theorem mesh_val (j : ℕ) : (mesh j).val = ((2 : ℝ) ^ j)⁻¹ := by
  change ((2 ^ j : ℕ) : ℝ)⁻¹ = _
  rw [Nat.cast_pow, Nat.cast_ofNat]

theorem mesh_le_one (j : ℕ) : (mesh j).val ≤ 1 := by
  rw [mesh_val]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

/-- The plateau at twice the scale. -/
def wide : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num)) :
      Point 2 ≃L[ℝ] Point 2) plateau

theorem wide_apply (x : Point 2) : wide x = plateau ((1 / 2 : ℝ) • x) := rfl

/-- The variance of one component at the radius `2 ^ j`. -/
def reading (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (f : RealTest) (j : ℕ) : ℝ :=
  ∫ σ, (latticeField (varianceUnit ν hg) (mesh j) σ (componentTest 0 f)) ^ 2 ∂ν.toMeasure

theorem reading_wide (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (j : ℕ) :
    reading hg wide j = 8 * (susceptibility ν (2 ^ (j + 1)) / susceptibility ν (2 ^ j)) *
      reading hg plateau (j + 1) := by
  let c := amplitude ν (2 ^ j) / amplitude ν (2 ^ (j + 1))
  have hp (i : ℕ) : 0 < amplitude ν (2 ^ i) := amplitude_pos hg (by positivity)
  have hs (i : ℕ) : 0 < susceptibility ν (2 ^ i) := susceptibility_pos hg _
  have he (σ : SpinConfiguration N) :
      latticeField (varianceUnit ν hg) (mesh j) σ (componentTest 0 wide) =
        c * latticeField (varianceUnit ν hg) (mesh (j + 1)) σ (componentTest 0 plateau) := by
    have h₁ := hasSum_component (isLatticeField (varianceUnit ν hg)) (mesh j) σ 0 wide
    have h₂ := (hasSum_component (isLatticeField (varianceUnit ν hg))
      (mesh (j + 1)) σ 0 plateau).mul_left c
    refine h₁.unique (h₂.congr_fun fun x => ?_)
    have hx : wide (latticePoint (mesh j).val x) = plateau (latticePoint (mesh (j + 1)).val x) := by
      rw [wide_apply]
      congr 1
      funext i
      change 1 / 2 * ((mesh j).val * (x i : ℝ)) = (mesh (j + 1)).val * (x i : ℝ)
      rw [mesh_val, mesh_val, pow_succ, mul_inv]
      ring
    rw [hx, meshRadius_mesh, meshRadius_mesh]
    unfold c
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ (hp _).ne']
  have hc : c ^ 2 = 8 * (susceptibility ν (2 ^ (j + 1)) / susceptibility ν (2 ^ j)) := by
    have h (i : ℕ) := amplitude_sq_mul hg (ν := ν) (n := 2 ^ i) (by positivity)
    have h' (i : ℕ) : amplitude ν (2 ^ i) ^ 2 =
        (((2 : ℝ) ^ i) ^ 3 * susceptibility ν (2 ^ i))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h i
    rw [div_pow, h', h', pow_succ (2 : ℝ) j]
    have := (hs j).ne'
    have := (hs (j + 1)).ne'
    field_simp
    norm_num
  unfold reading
  simp only [he, mul_pow, integral_const_mul, hc]

theorem reading_lower (hi : Mesh.Input ν) (j : ℕ) :
    1 / (N : ℝ) ≤ reading hi.positive.twoPoint_nonneg plateau j := by
  have hg := hi.positive.twoPoint_nonneg
  let n := meshRadius (mesh j)
  have h0 : (0 : Site) ∈ box n := by simp [box, Fintype.mem_piFinset]
  have h := pair_lower_of_plateau hi.symmetric hi.reflected.stationary
    (isLatticeField (varianceUnit ν hg)) (mesh j) 0 plateau plateau
    plateau_nonneg plateau_nonneg (box n) (box n) (by
      intro x hx d hd
      have hx' : x ∈ box (2 * n) := by simpa using add_mem_double_box hx h0
      rw [plateau_sample (mesh_le_one j) hx',
        plateau_sample (mesh_le_one j) (add_mem_double_box hx hd), one_mul])
  simp only [← sq] at h
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← amplitude_sq_mul hg (meshRadius_pos (mesh j))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast cube_le_card_box n) (susceptibility_pos hg n).le) (sq_nonneg _)

theorem reading_pos (hi : Mesh.Input ν) (j : ℕ) :
    0 < reading hi.positive.twoPoint_nonneg plateau j :=
  (by positivity : (0 : ℝ) < 1 / (N : ℝ)).trans_le (reading_lower hi j)

/-- The accumulated loss against quadratic growth. -/
def loss (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (j : ℕ) : ℝ :=
  2 * j - dyadicLog (susceptibility ν) j - Real.logb 2 (reading hg plateau j)

theorem loss_step (hi : Mesh.Input ν) (j : ℕ) :
    loss hi.positive.twoPoint_nonneg (j + 1) - loss hi.positive.twoPoint_nonneg j =
      5 + Real.logb 2 (reading hi.positive.twoPoint_nonneg plateau j) -
        Real.logb 2 (reading hi.positive.twoPoint_nonneg wide j) := by
  have hg := hi.positive.twoPoint_nonneg
  have hs (i : ℕ) : 0 < susceptibility ν (2 ^ i) := susceptibility_pos hg _
  rw [reading_wide, Real.logb_mul (by have := hs j; have := hs (j + 1); positivity)
    (reading_pos hi _).ne', Real.logb_mul (by norm_num) (div_pos (hs _) (hs _)).ne',
    Real.logb_div (hs _).ne' (hs _).ne', show (8 : ℝ) = 2 ^ 3 by norm_num, logb_two_pow]
  unfold loss dyadicLog
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
