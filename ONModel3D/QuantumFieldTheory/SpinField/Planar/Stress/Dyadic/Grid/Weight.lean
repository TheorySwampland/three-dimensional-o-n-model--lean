module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Signal

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Average

/-! # Cell-averaged channels of the net -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

def embed (x : Site) : Point 2 := fun i => x i

/-- Use the susceptibility in a window of twice the integer radius.
All scales of the same physical net use this one lattice unit. -/
def normalization (ν : Law) (ℓ : ℝ) : ℝ :=
  (Real.sqrt (ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊)))⁻¹

namespace Window

variable (W : Window)

/-- The field is constant on the unit lattice cells. The height is held
fixed for the center and angle derivatives. -/
def weight (ν : Law) (k ℓ : ℝ) (g : SpinGroup 3) (u : ℝ) (z : Point 2)
    (b : Option Posterior.Axis) (x : Site) : ℝ :=
  Real.sqrt u * Real.sqrt (k ^ 3) * normalization ν ℓ *
    ∫ t in Response.Cell.cube, W.profile k b g ((k / ℓ) • (embed x + t - z))

def price (k : ℝ) : ℝ :=
  2 * Real.sqrt (k ^ 3) * (W.bound * (2 * (k + 2)))

variable {k ℓ u : ℝ}

theorem price_pos (hk : 1 ≤ k) : 0 < W.price k := by
  have hW := W.bound_pos
  unfold price
  positivity

theorem measurable_weight {Ω : Type} [MeasurableSpace Ω] (ν : Law) (k ℓ : ℝ)
    {g : Ω → SpinGroup 3} {u : Ω → ℝ} {z : Ω → Point 2} (hg : Measurable g)
    (hu : Measurable u) (hz : Measurable z) (b : Option Posterior.Axis) (x : Site) :
    Measurable fun ω => W.weight ν k ℓ (g ω) (u ω) (z ω) b x := by
  let p := fun v : Ω × Point 2 => (k / ℓ) • (embed x + v.2 - z v.1)
  have hp : Measurable p :=
    ((measurable_const (a := embed x)).add measurable_snd |>.sub (hz.comp measurable_fst)).const_smul (k / ℓ)
  have hf := (W.continuous_profile k b).measurable.comp ((hg.comp measurable_fst).prodMk hp)
  exact ((hu.sqrt.mul measurable_const).mul measurable_const).mul
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Response.Cell.cube)).measurable

theorem weight_le (ν : Law) (hk : 1 ≤ k) (ℓ : ℝ) (g : SpinGroup 3)
    (hu : u ≤ 2) (z : Point 2) (b : Option Posterior.Axis) (x : Site) :
    |W.weight ν k ℓ g u z b x| ≤ W.price k * normalization ν ℓ := by
  let f := fun t : Point 2 => W.profile k b g ((k / ℓ) • (embed x + t - z))
  have hb (t : Point 2) : ‖f t‖ ≤ W.bound * (2 * (k + 2)) :=
    (Real.norm_eq_abs _).le.trans (W.profile_bound hk _ _ _)
  have hi := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    Response.Cell.compact_cube.measure_lt_top (f := f) (.of_forall hb)
  rw [Real.norm_eq_abs, Response.Cell.cube_mass, mul_one] at hi
  have hu' := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0 : ℝ) ≤ 2), hu.trans (by norm_num)⟩
  have hn : 0 ≤ normalization ν ℓ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [weight, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ Real.sqrt u * Real.sqrt (k ^ 3) * normalization ν ℓ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg _)) hn) hi
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold price
  ring

theorem weight_support {ν : Law} {g : SpinGroup 3} {z : Point 2}
    {b : Option Posterior.Axis} {x : Site} (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ)
    (hw : W.weight ν k ℓ g u z b x ≠ 0) :
    ‖embed x - z‖ ≤ ℓ / 2 := by
  have hp : 0 < k := by linarith
  have hq : 0 < ℓ := by linarith
  by_contra! h
  apply hw
  rw [weight]
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_)
  by_contra he
  have hy := W.profile_support k b g he
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ k / ℓ),
    div_mul_eq_mul_div, div_le_iff₀ hq, one_mul] at hy
  have ht' := Response.Cell.displacement ht 1
  rw [one_smul, abs_one] at ht'
  have hn : ‖embed x - z‖ ≤ ‖embed x + t - z‖ + ‖t‖ := by
    have he' : embed x - z = embed x + t - z - t := by abel
    exact he' ▸ norm_sub_le _ _
  nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (embed x + t - z))]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
