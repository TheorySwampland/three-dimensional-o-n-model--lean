module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Complex
import Mathlib.Tactic.Ring

/-! The half per packet in the second assembly pays exactly for complexification. -/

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

include hb hp hD in
theorem round_cost (ht : t.Nonempty) :
    ∃ f : ContinuousMultilinearMap ℂ (fun _ : ↥t => Hull (Common E)) (Hull (Common E)),
      ‖f‖ ≤ exp (4*(k:ℝ)*((∑ j ∈ t, (site j).card : ℕ):ℝ)) ∧
      ∀ x : ↥t → Common E, f (fun j => embed _ (x j)) =
        embed _ (Spherical.Projection.Carrier.round M z s S P b p D k t site ht x) := by
  obtain ⟨f,hf,he⟩ := complexify (Spherical.Projection.Carrier.round M z s S P b p D k t site ht)
  refine ⟨f,hf.trans ?_,he⟩
  rw [Fintype.card_coe,Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_left (round_bound M z s S P k t site ht hb hp hD)
    (pow_nonneg (by norm_num) _)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
