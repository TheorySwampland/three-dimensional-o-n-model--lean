module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Covariance

/-! The linear and angular probe coordinates under an orthogonal
change of frame. The angular component picks up the orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open QFTInfra.Foundation Stress Stress.Fixed.Construction.Mesh Matrix

def frame (Q : Tensor) (b c : Chain.Label) : ℝ :=
  if b.1 = c.1 then Q c.2 b.2 * (if b.1 = 0 then 1 else Q.det) else 0

theorem frame_probe (Q : Tensor) (b : Chain.Label) :
    Chain.turn Q (Chain.probe b) = ∑ c, frame Q b c • Chain.probe c := by
  rcases b with ⟨b,i⟩
  fin_cases b <;> ext j <;>
    simp [Chain.probe, Chain.turn, frame, Fintype.sum_prod_type, Fin.sum_univ_two,
      Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
