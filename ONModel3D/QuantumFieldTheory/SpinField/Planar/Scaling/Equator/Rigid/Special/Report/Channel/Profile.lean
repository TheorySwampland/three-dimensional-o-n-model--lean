module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Chain.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeWeight

/-! # The six velocities in a moving orthogonal frame

In the angular term the orientation from the cross product cancels
the orientation of the axial probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Channel

open Critical MeasureTheory Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open QFTInfra.Foundation Matrix StatisticalMechanics.PhaseDiagram

variable {Q : Tensor} (hQ : Q.transpose * Q = 1)

def spin : SpinGroup 3 := (Grid.Cube.exists_frame Q hQ).choose

theorem spin_apply (x : Point 2) : Grid.turn (spin hQ) x = Q.mulVec x :=
  (Grid.Cube.exists_frame Q hQ).choose_spec x

def act (H : Grid.Marks) : Grid.Net.Public H ≃ᵐ Grid.Net.Public H :=
  (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.mulLeft (spin hQ)).prodCongr (.refl _))

theorem preserving (H : Grid.Marks) :
    MeasurePreserving (act hQ H) (Grid.Net.law H).toMeasure (Grid.Net.law H).toMeasure :=
  (MeasurePreserving.id Root.offsetLaw.toMeasure).prod
    ((measurePreserving_mul_left (uniformGroup 3).toMeasure (spin hQ)).prod
      (MeasurePreserving.id H.law.toMeasure))

private theorem velocity_sum (k : ℝ) (b : Chain.Label) (x : Point 2) :
    Grid.turn (spin hQ) (Grid.Window.velocity k b x) =
      ∑ c, frame Q b c • Grid.Window.velocity k c (Grid.turn (spin hQ) x) := by
  let p := Chain.probe b
  have he : k • (Chain.turn Q p).1 + (Q *ᵥ x) ⨯₃ (Chain.turn Q p).2 =
      Q *ᵥ (k • p.1 + x ⨯₃ p.2) := by
    simp only [Chain.turn,map_smul,Chain.ortho_cross hQ,smul_smul,Chain.det_sq hQ,
      one_smul,mulVec_add,mulVec_smul]
  unfold p at he
  rw [frame_probe] at he
  rw [spin_apply,spin_apply,Grid.Window.velocity,mulVec_neg,← he]
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,Finset.smul_sum,
    map_sum,map_smul,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    rw [Grid.Window.velocity,smul_neg,smul_add,smul_comm k]

theorem profile (W : Grid.Window) (k : ℝ) (b : Chain.Label) (g : SpinGroup 3) (x : Point 2) :
    W.profile k (some b) g x =
      ∑ c, frame Q b c * W.profile k (some c) (spin hQ * g) (Grid.turn (spin hQ) x) := by
  let T : Point 2 →ₗ[ℝ] Point 2 :=
    { toFun := Grid.turn (spin hQ * g)⁻¹
      map_add' := Grid.turn_add _
      map_smul' := Grid.turn_smul _ }
  simp only [Grid.Window.profile,Grid.Cube.remove_frame]
  rw [← Grid.Cube.remove_frame (spin hQ) g (Grid.Window.velocity k b x),velocity_sum]
  rw [show Grid.turn (spin hQ * g)⁻¹ = T from rfl,map_sum,map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Channel
end
