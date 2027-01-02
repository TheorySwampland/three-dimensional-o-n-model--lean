module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Trade

/-! A retained exterior changes the spherical charge by a bounded measurable ratio. Its cost uses the incoming width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

namespace Background

open Spherical.Atlas
variable {α : Type} [Fintype α]
    (q : α → Atlas.Space) (d : α → ℝ) (hd : ∀ i, 0 < d i)
    (ha : a.val ≤ θ.val)
local notation "D" => 1/(m:ℝ)

def ratio (a θ : Wide) (w : W) := Surface.charge a w / price M q d D θ w.2.val

theorem measurable_ratio (a θ : Wide) :
    Measurable (fun w : W => ratio q d a θ w) :=
  (Surface.charge_measurable _).div
    ((measurable_price M q d D θ).comp (measurable_subtypeVal.comp measurable_snd))

include hd ha

theorem mono (M : Model F) (s : ℝ) (g : Graph) :
    price M q d s a g ≤ price M q d s θ g :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha (extent_nonneg q d s g hd)))
    (mul_nonneg (pow_nonneg M.cost_pos.le _) (pow_nonneg M.mark_pos.le _))

theorem ratio_bound (w : W) :
    |ratio q d a θ w| ≤ exp (a.val * gapRate F.ratio.val * Gap.total q d D) := by
  unfold ratio
  rw [abs_of_pos (div_pos (Surface.charge_pos a w) (price_pos ..))]
  exact (div_le_iff₀ (price_pos ..)).mpr ((full_le M q d D a w.2.val hd).trans
    (mul_le_mul_of_nonneg_left (mono q d hd ha M D w.2.val) (Real.exp_pos _).le))

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
