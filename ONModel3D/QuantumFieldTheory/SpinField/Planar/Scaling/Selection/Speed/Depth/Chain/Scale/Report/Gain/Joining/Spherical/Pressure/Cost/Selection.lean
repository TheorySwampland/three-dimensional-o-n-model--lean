module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Round

/-! Select the joint decoder on every label set, with the empty label set sent to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Registration
open Spherical.Projection.Carrier
open Acceleration.Scalar
open scoped Classical

variable {κ I J E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ}
    (M : Model F) (z : I → Atlas.Space) (s : ℝ)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) {b p D : ℝ}
    (k : ℕ) (site : J → Finset I) (t : Finset J)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1+‖S‖*‖P‖ ≤ D)

def selected (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1+‖S‖*‖P‖ ≤ D) :
    ContinuousMultilinearMap ℂ (fun _ : ↥t => Hull (Common E)) (Hull (Common E)) :=
  if ht : t.Nonempty then (round_cost M z s S P k site t hb hp hD ht).choose else 0

theorem selected_bound :
    ‖selected M z s S P k site t hb hp hD‖ ≤
      exp (4*(k:ℝ)*((∑ j ∈ t, (site j).card : ℕ):ℝ)) := by
  unfold selected
  split
  next ht => exact (round_cost M z s S P k site t hb hp hD ht).choose_spec.1
  rw [norm_zero]
  exact (exp_pos _).le

theorem selected_read (ht : t.Nonempty) (x : ↥t → Common E) :
    selected M z s S P k site t hb hp hD (fun j => embed _ (x j)) =
    embed _ (Spherical.Projection.Carrier.round M z s S P b p D k t site ht x) := by
  rw [selected,dite_eq_left ht]
  exact (round_cost M z s S P k site t hb hp hD ht).choose_spec.2 x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
