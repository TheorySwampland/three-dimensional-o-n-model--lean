module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Geometry
public import Mathlib.Algebra.Group.EvenFunction

/-! # Inversion of a cell-averaged signal and its derivatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Matrix

theorem turn_neg (g : SpinGroup 3) (x : Point 2) : turn g (-x) = -(turn g x) :=
  congrArg WithLp.ofLp (map_neg g.val (WithLp.toLp 2 x))

theorem cell_neg (f : Point 2 → ℝ) :
    (∫ t in Response.Cell.cube, f (-t)) = ∫ t in Response.Cell.cube, f t := by
  have he (t : Point 2) : Response.Cell.cube.indicator f (-t) =
      Response.Cell.cube.indicator (fun x => f (-x)) t := by
    have hi : -t ∈ Response.Cell.cube ↔ t ∈ Response.Cell.cube := by
      simp [Response.Cell.cube]
    by_cases h : t ∈ Response.Cell.cube
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hi.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hi.mp h)]
  have h := integral_neg_eq_self (Response.Cell.cube.indicator f) volume
  simpa only [he, integral_indicator Response.Cell.compact_cube.measurableSet] using h

namespace Window

variable (W : Window)

theorem derivative_even (he : Function.Even W.value) (x y : Point 2) :
    fderiv ℝ W.value (-x) y = -fderiv ℝ W.value x y := by
  have hd := (W.smooth.differentiable (by simp) (-x)).hasFDerivAt.comp x
    (hasFDerivAt_id (𝕜 := ℝ) x).neg
  rw [show W.value ∘ Neg.neg = W.value from funext he] at hd
  have hh := DFunLike.congr_fun hd.fderiv y
  change fderiv ℝ W.value x y = fderiv ℝ W.value (-x) (-y) at hh
  rw [map_neg] at hh
  rw [hh, neg_neg]

theorem profile_reflect (he : Function.Even W.value) (k : ℝ) (b : Option Posterior.Axis)
    (g : SpinGroup 3) (x : Point 2) :
    W.profile k b g (-x) = b.elim 1 Posterior.parity * W.profile k b g x := by
  cases b with
  | none => simp only [profile, turn_neg, he _, Option.elim_none, one_mul]
  | some b =>
    rw [profile, turn_neg, W.derivative_even he, profile]
    by_cases hb : b.1 = 0
    · simp [velocity, Chain.probe, hb, Posterior.parity]
    · simp [velocity, Chain.probe, hb, Posterior.parity, turn_neg]
      rw [← neg_cross x (Pi.single b.2 1), turn_neg, map_neg]

theorem weight_reflect (he : Function.Even W.value) (ν : Law)
    (k ℓ : ℝ) (g : SpinGroup 3) (a : ℝ) (z : Point 2)
    (b : Option Posterior.Axis) (x : Site) :
    W.weight ν k ℓ g a (-z) b x =
      b.elim 1 Posterior.parity * W.weight ν k ℓ g a z b (-x) := by
  rw [weight, weight, ← cell_neg, mul_left_comm (b.elim 1 Posterior.parity),
    ← integral_const_mul (b.elim 1 Posterior.parity)]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [show embed x + -t - -z = -(embed (-x) + t - z) by rw [embed_neg]; abel,
    smul_neg, W.profile_reflect he]

theorem channel_reflect (he : Function.Even W.value) (ν : Law) (r : ℕ)
    (k ℓ : ℝ) (g : SpinGroup 3) (a : ℝ) (z : Point 2)
    (b : Option Posterior.Axis) (j : Fin 2) (σ : SpinConfiguration 2) :
    W.channel ν r k ℓ g a (-z) b j (σ ∘ Neg.neg) =
      b.elim 1 Posterior.parity * W.channel ν r k ℓ g a z b j σ := by
  have here (x : Site) (h : x ∈ box r) : -x ∈ box r := by
    simpa only [mem_box_norm, norm_neg] using h
  rw [channel, channel, Signal.field, Signal.field, Finset.mul_sum]
  refine Finset.sum_bij (fun x _ => -x) here (fun _ _ _ _ e => neg_injective e)
    (fun x hx => ⟨-x, here x hx, neg_neg _⟩) ?_
  intro x _
  rw [W.weight_reflect he, mul_assoc]
  rfl

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
