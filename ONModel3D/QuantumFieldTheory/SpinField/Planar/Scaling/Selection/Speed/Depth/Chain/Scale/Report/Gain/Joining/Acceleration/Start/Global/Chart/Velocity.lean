module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Paired

/-! Analytic tests of the cloud-normalized kernel recover the same upper-width physical derivative in every smaller paid interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

variable {α : Type} [Fintype α]
    (q : α → Atlas.Space) (d : α → ℝ) (hd : ∀ i, 0 < d i)
    (ha : a.val ≤ θ.val)
local notation "X" => Surface.State Unit Unit M n

variable (R : Rows M n) {T S : Reading Unit Unit M n}

theorem retained_velocity (hT : Scaled η θ T)
    (hs : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j (w : X),
      Background.price M q d D a w.2.val * S a j w = Surface.charge a w * T a j w)
    (hr : ∀ j (w : X), ∑ i ∈ range (j+1),
        N.eval _ (tag w.1 (∑ p, R p i w.2)) (T θ (j-i)) =
      ((j+1:ℕ):ℝ) * (Surface.charge θ w * T θ (j+1) w)) :
    Velocity η θ (retained q d hd θ R) S := by
  intro a hl hu j w
  have hp := Background.price_pos M q d D a w.2.val
  have ht (k) (w : X) : Background.price M q d D a w.2.val * S a k w =
      Surface.charge θ w * T θ k w :=
    (hs a hl hu k w).trans (hT a θ hl hu le_rfl k w)
  apply mul_left_cancel₀ hp.ne'
  rw [mul_sum,mul_left_comm (Background.price M q d D a w.2.val),ht]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hr j w)
  rw [retained,dite_eq_left hu,map_smul,_root_.smul_apply,smul_eq_mul,
    mul_inv_cancel_left₀ hp.ne']
  exact adjust_eval q d hd hu _ w.1 _ _ (fun g => ht _ (w.1,g))

theorem retained_series {T₀ : Wide → ℝ → Table.Map X}
    (h₀ : ∀ a, AnalyticAt ℝ (T₀ a) 0)
    (ht : Scaled η θ (fun a => coeff 0 (T₀ a)))
    (hr : ∀ j (w : X), ∑ i ∈ range (j+1),
        N.eval _ (tag w.1 (∑ p, R p i w.2)) (coeff 0 (T₀ θ) (j-i)) =
      ((j+1:ℕ):ℝ) * (Surface.charge θ w * coeff 0 (T₀ θ) (j+1) w)) :
    Velocity η θ (retained q d hd θ R)
      (fun a => coeff 0 (Background.reprice q d hd (le_refl a.val) ∘ T₀ a)) :=
  retained_velocity q d hd R ht
    (fun a _ _ j w => Background.reprice_coeff q d hd (le_refl a.val) (h₀ a) j w) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
