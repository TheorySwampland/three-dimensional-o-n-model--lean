module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Selection

/-! Real packet evaluations cancel all advance assembly charges, including a singleton component. -/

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

theorem selected_scaled (ht : t.Nonempty) (x : ↥t → Common E) :
    selected M z s S P k site t hb hp hD (fun j => embed _ (extra b p D • x j)) =
      embed _ (Spherical.Projection.Price.weight b p (4*k) (t.biUnion site).card •
        gather M z s S P t site ht x) := by
  rw [selected_read M z s S P k site t hb hp hD ht (fun j => extra b p D • x j),
    Spherical.Projection.Carrier.round,_root_.smul_apply,
    ContinuousMultilinearMap.map_smul_univ _ (fun _ => extra b p D) x,prod_const,
    card_univ,Fintype.card_coe,smul_smul]
  have hd : 1 ≤ D := (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans hD
  rw [mul_right_comm,← mul_pow,inv_mul_cancel₀ (extra_pos hb p hd).ne',one_pow,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
