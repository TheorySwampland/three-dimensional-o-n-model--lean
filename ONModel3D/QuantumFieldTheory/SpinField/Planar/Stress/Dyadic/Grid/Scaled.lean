module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Sample

/-! # The two local profile estimates at comparable mesh spacings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


open Response.Root

def scaledFirst (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (d : ℝ) (a : Label) : C(Point 2, ℝ) :=
  ⟨generator W k g (d • x) (dilate d (probe a)),
    continuous_generator W k g _ _⟩

theorem scaledFirst_basis (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (d : ℝ) (a : Label) :
    scaledFirst W k g x d a =
      ∑ c, (value (globalProbe x c) (probe a) * cost d c) • sensorFunction W k g (some c) := by
  ext y
  simp only [scaledFirst, sensorFunction, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, generator_basis, dilate_value]

def profilePrice (W : Grid.Window) (k : ℝ) :=
  max (firstPrice W k * 2002) (secondPrice W k * 2002^2)

variable {ν μ : Grid.Law} {k ℓ u d M : ℝ} {r : ℕ} {x : Point 2}

theorem profilePrice_pos (W : Grid.Window) (hk : 0 ≤ k) : 0 < profilePrice W k :=
  (mul_pos (firstPrice_pos W hk) (by norm_num : (0 : ℝ) < 2002)).trans_le (le_max_left _ _)

theorem scaledFirst_bound (W : Grid.Window) (hk : 0 ≤ k) (g : SpinGroup 3)
    (hd : |d| ≤ 2) (hM : 1 ≤ M) (hx : ‖x‖ ≤ 500 * M) (a : Label) (y : Point 2) :
    |scaledFirst W k g x d a y| ≤ M * profilePrice W k := by
  refine (generator_bound W hk g (scaled_speedBound hd hM hx a) y).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith : 0 ≤ M))
  exact le_of_eq (by ring)

theorem scaledSecond_bound (W : Grid.Window) (hk : 0 ≤ k) (g : SpinGroup 3)
    (hd : |d| ≤ 2) (hM : 1 ≤ M) (hx : ‖x‖ ≤ 500 * M) (a b : Label) (y : Point 2) :
    |scaledSecond W k g x d a b y| ≤ M^2 * profilePrice W k := by
  refine (orderedProfile_bound W hk g (scaled_speedBound hd hM hx a)
    (scaled_speedBound hd hM hx b) y).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg M))
  exact le_of_eq (by ring)

theorem controlled_first_div (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input ν r μ)
    (W : Grid.Window) (g : SpinGroup 3) (hd : |d| ≤ 2) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ 500 * M) (a : Label) (z : Point 2) (j : Fin 2) :
    let C := sampleVariance k (profilePrice W k)
    Posterior.Controlled μ (Signal.rate C) (max 2 C)
      (fun σ => sample ν r k ℓ u z j (scaledFirst W k g x d a) σ / M) := by
  have hk' : 0 ≤ k := by linarith
  exact controlled_sample_div (f := scaledFirst W k g x d a) hν hk hℓ hu hμ
    (fun _ h => generator_support h) (profilePrice_pos W hk').le (zero_lt_one.trans_le hM)
    (scaledFirst_bound W hk' g hd hM hx a) z j

theorem controlled_second_div (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input ν r μ)
    (W : Grid.Window) (g : SpinGroup 3) (hd : |d| ≤ 2) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ 500 * M) (a b : Label) (z : Point 2) (j : Fin 2) :
    let C := sampleVariance k (profilePrice W k)
    Posterior.Controlled μ (Signal.rate C) (max 2 C)
      (fun σ => sample ν r k ℓ u z j (scaledSecond W k g x d a b) σ / M^2) := by
  have hk' : 0 ≤ k := by linarith
  exact controlled_sample_div (f := scaledSecond W k g x d a b) hν hk hℓ hu hμ
    (fun _ h => orderedProfile_support h) (profilePrice_pos W hk').le (by positivity)
    (scaledSecond_bound W hk' g hd hM hx a b) z j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
