module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Modest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Channel

/-! The channels of a grid and their derivatives have modest moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Variation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain Stress.Fixed.Construction.Mesh.Chain.Variation

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

open Response.Root

variable {ν μ : Grid.Law} {k ℓ u d M : ℝ} {r : ℕ} {x : Point 2}

theorem controlled_first_div (hν : Row β ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input β ν r μ)
    (W : Grid.Window) (g : SpinGroup 3) (hd : |d| ≤ 2) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ 500 * M) (a : Chain.Label) (z : Point 2) (j : Fin 2) :
    let C := sampleVariance k (profilePrice W k)
    Posterior.Controlled μ (Signal.rate C) (max 2 C)
      (fun σ => Variation.sample ν r k ℓ u z j (scaledFirst W k g x d a) σ / M) := by
  have hk' : 0 ≤ k := by linarith
  exact controlled_sample_div (f := scaledFirst W k g x d a) hν hk hℓ hu hμ
    (fun _ h => generator_support h) (profilePrice_pos W hk').le (zero_lt_one.trans_le hM)
    (scaledFirst_bound W hk' g hd hM hx a) z j

theorem controlled_second_div (hν : Row β ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input β ν r μ)
    (W : Grid.Window) (g : SpinGroup 3) (hd : |d| ≤ 2) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ 500 * M) (a b : Chain.Label) (z : Point 2) (j : Fin 2) :
    let C := sampleVariance k (profilePrice W k)
    Posterior.Controlled μ (Signal.rate C) (max 2 C)
      (fun σ => Variation.sample ν r k ℓ u z j (scaledSecond W k g x d a b) σ / M^2) := by
  have hk' : 0 ≤ k := by linarith
  exact controlled_sample_div (f := scaledSecond W k g x d a b) hν hk hℓ hu hμ
    (fun _ h => orderedProfile_support h) (profilePrice_pos W hk').le (by positivity)
    (scaledSecond_bound W hk' g hd hM hx a b) z j

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

open Real

variable {W : Grid.Window} {k L : ℝ}

namespace ModestAt
open Stress.Fixed.Construction.Mesh.Chain.Variation.ModestAt

variable (h : ModestAt W k L) {ν μ : Grid.Law} {r : ℕ} {ℓ u : ℝ}
    {x : Point 2} {X Y Z : Motion}

include h

private theorem cost_le {C : ℝ} (hC : C ≤ exp L) :
    C * (exp (2*L) ^ 3)^2 ≤ exp (L^2) := by
  refine (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans ?_
  rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  nlinarith [h.large]

theorem of_sample (hν : Row β ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input β ν r μ) (z : Point 2) (i : Fin 2) (f : C(Point 2, ℝ))
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ 1)
    (hb : ∀ y, |f y| ≤ exp (2*L)^3 * motionPrice W k) :
    Flow.Modest μ L ⇑(Variation.sample ν r k ℓ u z i f) := by
  let a := Signal.rate (modestPrice W k)
  let B := max 2 (modestPrice W k)
  let D := exp (2*L) ^ 3
  have hD : 1 ≤ D := one_le_pow₀ h.growth
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have ha : 0 < a := Signal.rate_pos _
  have ht : Posterior.Controlled μ (a / D^2) (B * D^2) ⇑(Variation.sample ν r k ℓ u z i f) :=
    (controlled_sample_div hν h.kmin hℓ hu hμ hs h.price_pos.le
      (zero_lt_one.trans_le hD) hb z i).of_div hD (zero_le_one.trans hB)
  refine Flow.modest_of_control h.large (by positivity)
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hD)) ?_ ((ModestAt.cost_le h) h.budget) ht
  rw [inv_div, div_eq_mul_inv, mul_comm]
  exact (ModestAt.cost_le h) h.rate

theorem sensor (hν : Row β ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input β ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (b : Option Chain.Label) :
    Flow.Modest μ L ⇑(Variation.sample ν r k ℓ u z i (sensorFunction W k g b)) := by
  refine (ModestAt.of_sample h) hν hℓ hu hμ z i _
    (fun y hy => W.profile_support k b g hy) fun y => ?_
  have hb : W.bound * (2 * (k + 2)) ≤ motionPrice W k :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact ((W.profile_bound (by linarith [h.kmin] : 1 ≤ k) b g y).trans hb).trans
    (le_mul_of_one_le_left h.price_pos.le (one_le_pow₀ h.growth))

theorem first (hν : Row β ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input β ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (hX : SpeedBound x X (exp (2*L))) :
    Flow.Modest μ L ⇑(Variation.sample ν r k ℓ u z i (firstFunction W k g x X)) := by
  refine (ModestAt.of_sample h) hν hℓ hu hμ z i _
    (fun _ hy => generator_support hy) fun y => ?_
  have hb : firstPrice W k ≤ motionPrice W k :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine (generator_bound W (by linarith [h.kmin] : 0 ≤ k) g hX y).trans ?_
  rw [mul_comm]
  exact mul_le_mul (le_self_pow₀ h.growth (by decide)) hb
    (firstPrice_pos W (by linarith [h.kmin])).le (by positivity)

theorem second (hν : Row β ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input β ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (hX : SpeedBound x X (exp (2*L))) (hY : SpeedBound x Y (exp (2*L))) :
    Flow.Modest μ L ⇑(Variation.sample ν r k ℓ u z i (secondFunction W k g x X Y)) := by
  refine (ModestAt.of_sample h) hν hℓ hu hμ z i _
    (fun _ hy => orderedProfile_support hy) fun y => ?_
  have hb : secondPrice W k ≤ motionPrice W k :=
    (le_max_left _ _).trans (le_max_right _ _)
  refine (orderedProfile_bound W (by linarith [h.kmin] : 0 ≤ k) g hX hY y).trans ?_
  rw [mul_assoc, ← sq, mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ h.growth (by decide)) hb
    (secondPrice_pos W (by linarith [h.kmin])).le (by positivity)

theorem third (hν : Row β ν) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2)
    (hμ : Grid.Input β ν r μ) (g : SpinGroup 3) (z : Point 2) (i : Fin 2)
    (hX : SpeedBound x X (exp (2*L))) (hY : SpeedBound x Y (exp (2*L)))
    (hZ : SpeedBound x Z (exp (2*L))) :
    Flow.Modest μ L ⇑(Variation.sample ν r k ℓ u z i (thirdFunction W k g x X Y Z)) := by
  refine (ModestAt.of_sample h) hν hℓ hu hμ z i _
    (fun _ hy => thirdProfile_support hy) fun y => ?_
  have hb : thirdPrice W k ≤ motionPrice W k :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine (thirdProfile_bound W (by linarith [h.kmin] : 0 ≤ k) g hX hY hZ
    (exp_pos _) (exp_pos _) y).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hb (by positivity))

end ModestAt

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Variation
end
