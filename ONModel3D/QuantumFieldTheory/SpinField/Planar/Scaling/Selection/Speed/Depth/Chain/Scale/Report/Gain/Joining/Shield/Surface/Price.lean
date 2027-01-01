module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Gap
import Mathlib.Tactic.Ring

/-! Pay the change of chart within the original slot norm. The exponential reserve covers both the number of legs and all chain marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Support (Fiber Carrier)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

open Activation.Record.Arc
open Real (exp)

variable {I Z : Type} {a θ : Wide} {c : ℝ}

def factor (c : ℝ) (w : Flow.Family) := c ^ count w.2

theorem measurable_factor (c : ℝ) : Measurable (factor c) :=
  (measurable_from_nat (f := fun k : ℕ => c^k)).comp
    (measurable_family (fun _ => measurable_count))

theorem Room.price (h : Room M G u r X n ρ) (b : Budget M G n ρ a θ c)
    (z : Atlas.Space) (hz : ‖z‖ = 1) (w : Fiber G u r X) :
    |factor c w.val| * Surface.price M (1/(n:ℝ)) a (image z hz ρ w.val) ≤
      Slot.price G θ.val w.val := by
  let v := image z hz ρ w.val
  let d := θ.val-a.val
  have hh := h.size_le z hz b w
  rw [factor,abs_pow,Surface.price,count_image,Slot.price]
  let l := w.val.1
  let k := count w.val.2
  let B := markPrice G.ratio.val
  let e := a.val * Surface.size F (1/(n:ℝ)) v
  change |c| ^ k * (M.cost^l * M.mark^k * exp e) ≤ G.cost^l * B^k * _
  calc
    _ = M.cost^l * (|c| * M.mark)^k * exp e := by rw [mul_pow]; ring
    _ ≤ (G.cost * exp d)^l * (B * exp d)^k * exp e :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ M.cost_pos.le b.cost _)
          (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) M.mark_pos.le) b.mark _)
          (pow_nonneg (mul_nonneg (abs_nonneg _) M.mark_pos.le) _)
          (pow_nonneg (mul_pos G.cost_pos (Real.exp_pos _)).le _)) (Real.exp_pos _).le
    _ = G.cost^l * B^k * exp (d*((l:ℝ)+k)+e) := by
      rw [mul_pow,mul_pow,Real.exp_add,mul_add,Real.exp_add,mul_comm d,mul_comm d,
        Real.exp_natCast_mul,Real.exp_natCast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh)
      (mul_nonneg (pow_nonneg G.cost_pos.le _) (pow_nonneg (markPrice_pos G.ratio.property).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
