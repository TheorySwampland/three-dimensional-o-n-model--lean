module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded function of a fixed word box only requires the
second moment of its exterior test to remove the clipping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open Network.Flow.Cut (clip abs_clip clip_loss)
open scoped BoundedContinuousFunction

variable {L B : ℝ}

theorem clip_error (hL : 0 < L) (x : ℝ) : |x-clip L x| ≤ x^2/L := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,div_pow,← pow_mul]
  exact clip_loss hL x

theorem continuous_block (b : Block) : Continuous b.value :=
  continuous_finsetProd _ fun i _ => continuous_eval_const (b.tests i)

def clipped (b : Block) (hL : 0 < L) : Field 2 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => clip L (b.value ω))
    (continuous_const.max (continuous_const.min (continuous_block b))) L
    fun ω => (Real.norm_eq_abs _).le.trans (abs_clip hL.le (b.value ω))

theorem square (b : Block) (hp : Collision.HasProducts Q) :
    Integrable (fun ω => b.value ω ^ 2) Q.toMeasure := by
  have he (ω) : b.value ω^2 = (b.join b).value ω := by rw [Block.value_join,sq]
  simp_rw [he]
  exact Block.value_integrable hp _

theorem cost (b : Block) (hp : Collision.HasProducts Q) (hL : 0 < L)
    {Y : Field 2 → ℝ} (hy : Measurable Y) (hB : 0 ≤ B) (hb : ∀ ω, |Y ω| ≤ B)
    (hc : (∫ ω, b.value ω ^ 2 ∂Q.toMeasure) ≤ C) :
    |(∫ ω, Y ω * b.value ω ∂Q.toMeasure) -
      (∫ ω, Y ω * clipped b hL ω ∂Q.toMeasure)| ≤ B*(C/L) := by
  have hu (ω) : ‖Y ω‖ ≤ B := (Real.norm_eq_abs _).le.trans (hb ω)
  have h₁ : Integrable (fun ω => Y ω * b.value ω) Q.toMeasure :=
    (b.value_integrable hp).bdd_mul hy.aestronglyMeasurable (.of_forall hu)
  have h₂ : Integrable (fun ω => Y ω * clipped b hL ω) Q.toMeasure :=
    ((clipped b hL).integrable Q.toMeasure).bdd_mul hy.aestronglyMeasurable (.of_forall hu)
  rw [← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (h₁.sub h₂).abs (((square b hp).div_const L).const_mul B)
    (fun ω => ?_)).trans ?_
  · change |Y ω * b.value ω - Y ω * clip L (b.value ω)| ≤ B*(b.value ω^2/L)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (hb ω) (clip_error hL _) (abs_nonneg _) hB
  · rw [integral_const_mul,integral_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hL.le) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
