module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Raw

/-! # Uniform eighteenth moments along a bounded rigid motion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


open Real

def firstFunction (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X : Motion) : C(Point 2, ℝ) :=
  ⟨generator W k g x X, continuous_generator W k g x X⟩

def motionPrice (W : Grid.Window) (k : ℝ) :=
  max (max (W.bound * (2 * (k + 2))) (firstPrice W k))
    (max (secondPrice W k) (thirdPrice W k))

def modestPrice (W : Grid.Window) (k : ℝ) := sampleVariance k (motionPrice W k)

/-- All scale restrictions here are independent of the motions and the input law. -/
structure ModestAt (W : Grid.Window) (k L : ℝ) : Prop where
  kmin : 4 ≤ k
  large : 64 ≤ L
  rate : (Signal.rate (modestPrice W k))⁻¹ ≤ Real.exp L
  budget : max 2 (modestPrice W k) ≤ Real.exp L

variable {W : Grid.Window} {k L : ℝ}

theorem modest (W : Grid.Window) (hk : 4 ≤ k) : ∀ᶠ L : ℝ in atTop, ModestAt W k L := by
  filter_upwards [eventually_ge_atTop 64, Real.tendsto_exp_atTop.eventually_ge_atTop
    (Signal.rate (modestPrice W k))⁻¹,
    Real.tendsto_exp_atTop.eventually_ge_atTop (max 2 (modestPrice W k))]
    with L hL hc hB using ⟨hk, hL, hc, hB⟩

namespace ModestAt

variable (h : ModestAt W k L) {ν μ : Grid.Law} {r : ℕ} {ℓ u : ℝ}
    {x : Point 2} {X Y Z : Motion}

include h

theorem growth : 1 ≤ exp (2*L) :=
  Real.one_le_exp (by linarith [h.large])

private theorem cost_le {C : ℝ} (hC : C ≤ exp L) :
    C * (exp (2*L) ^ 3)^2 ≤ exp (L^2) := by
  refine (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans ?_
  rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  nlinarith [h.large]

theorem price_pos : 0 < motionPrice W k :=
  (firstPrice_pos W (by linarith [h.kmin] : 0 ≤ k)).trans_le
    ((le_max_right _ _).trans (le_max_left _ _))

theorem of_sample (hν : IsFreeBoundaryState betaChi ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input ν r μ) (z : Point 2) (i : Fin 2) (f : C(Point 2, ℝ))
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1)
    (hb : ∀ y, |f y| ≤ exp (2*L)^3 * motionPrice W k) :
    Flow.Modest μ L ⇑(sample ν r k ℓ u z i f) := by
  let a := Signal.rate (modestPrice W k)
  let B := max 2 (modestPrice W k)
  let D := exp (2*L) ^ 3
  have hD : 1 ≤ D := one_le_pow₀ h.growth
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have ha : 0 < a := Signal.rate_pos _
  have ht : Posterior.Controlled μ (a / D^2) (B * D^2) ⇑(sample ν r k ℓ u z i f) :=
    (controlled_sample_div hν h.kmin hℓ hu hμ hs h.price_pos.le
      (zero_lt_one.trans_le hD) hb z i).of_div hD (zero_le_one.trans hB)
  refine Flow.modest_of_control h.large (by positivity)
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hD)) ?_ (h.cost_le h.budget) ht
  rw [inv_div, div_eq_mul_inv, mul_comm]
  exact h.cost_le h.rate

theorem sensor (hν : IsFreeBoundaryState betaChi ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (b : Option Label) :
    Flow.Modest μ L ⇑(sample ν r k ℓ u z i (sensorFunction W k g b)) := by
  refine h.of_sample hν hℓ hu hμ z i _
    (fun y hy => W.profile_support k b g hy) fun y => ?_
  have hb : W.bound * (2 * (k + 2)) ≤ motionPrice W k :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact ((W.profile_bound (by linarith [h.kmin] : 1 ≤ k) b g y).trans hb).trans
    (le_mul_of_one_le_left h.price_pos.le (one_le_pow₀ h.growth))

theorem first (hν : IsFreeBoundaryState betaChi ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (hX : SpeedBound x X (exp (2*L))) :
    Flow.Modest μ L ⇑(sample ν r k ℓ u z i (firstFunction W k g x X)) := by
  refine h.of_sample hν hℓ hu hμ z i _
    (fun _ hy => generator_support hy) fun y => ?_
  have hb : firstPrice W k ≤ motionPrice W k :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine (generator_bound W (by linarith [h.kmin] : 0 ≤ k) g hX y).trans ?_
  rw [mul_comm]
  exact mul_le_mul (le_self_pow₀ h.growth (by decide)) hb
    (firstPrice_pos W (by linarith [h.kmin])).le (by positivity)

theorem second (hν : IsFreeBoundaryState betaChi ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (hX : SpeedBound x X (exp (2*L))) (hY : SpeedBound x Y (exp (2*L))) :
    Flow.Modest μ L ⇑(sample ν r k ℓ u z i (secondFunction W k g x X Y)) := by
  refine h.of_sample hν hℓ hu hμ z i _
    (fun _ hy => orderedProfile_support hy) fun y => ?_
  have hb : secondPrice W k ≤ motionPrice W k :=
    (le_max_left _ _).trans (le_max_right _ _)
  refine (orderedProfile_bound W (by linarith [h.kmin] : 0 ≤ k) g hX hY y).trans ?_
  rw [mul_assoc, ← sq, mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ h.growth (by decide)) hb
    (secondPrice_pos W (by linarith [h.kmin])).le (by positivity)

theorem third (hν : IsFreeBoundaryState betaChi ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (hX : SpeedBound x X (exp (2*L))) (hY : SpeedBound x Y (exp (2*L)))
    (hZ : SpeedBound x Z (exp (2*L))) :
    Flow.Modest μ L ⇑(sample ν r k ℓ u z i (thirdFunction W k g x X Y Z)) := by
  refine h.of_sample hν hℓ hu hμ z i _
    (fun _ hy => thirdProfile_support hy) fun y => ?_
  have hb : thirdPrice W k ≤ motionPrice W k :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine (thirdProfile_bound W (by linarith [h.kmin] : 0 ≤ k) g hX hY hZ
    (exp_pos _) (exp_pos _) y).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hb (by positivity))

end ModestAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
