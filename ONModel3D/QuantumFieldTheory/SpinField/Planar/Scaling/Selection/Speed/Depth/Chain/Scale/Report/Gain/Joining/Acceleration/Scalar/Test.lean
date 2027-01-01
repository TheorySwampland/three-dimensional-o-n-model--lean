module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Constraint

/-! Every real test extends by direct evaluation on the
complexified input space, with no cost in its operator bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Metric

variable {M : ℕ} {C b D γ L s r : ℝ} {d : Data E F}
    {start : ℝ → F → E} {advance : ℝ → E → E}
    (p : Curve M C b D γ L s r d start advance)
    {t : ℝ} {P : AddSubgroup E} {Q : AddSubgroup F}


def test (f : Test F) : Hull F →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z => z.val f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖f‖ fun z => (z.val.le_opNorm f).trans_eq (mul_comm _ _)

theorem test_norm (f : Test F) : ‖test f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    (z.val.le_opNorm f).trans_eq (mul_comm _ _)

theorem test_embed (f : Test F) (x : F) : test f (embed F x) = (f x:ℂ) := embed_apply _ _

theorem test_zero : test (0 : Test F) = 0 := by
  ext1 z
  exact map_zero z.val

theorem Curve.preserves (t : ℝ) :
    Preserves (tower d) (p.seed t) (fun _ => p.step t) (image ⊤) (image ⊤) := by
  have h {G H : Type} [NormedAddCommGroup G] [NormedAddCommGroup H] [NormedSpace ℝ G]
      [NormedSpace ℝ H] (A : G →L[ℝ] H) : ∀ x ∈ image ⊤, extend A x ∈ image ⊤ := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨A x,trivial,(extend_embed A x).symm⟩
  refine ⟨fun j => h (d.Q j),fun j => h (d.S j),fun j => h (d.A j),fun j => h (d.R j),
    h d.J,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨_,trivial,(p.seed_form.read t x).symm⟩
  rintro _ _ ⟨x,_,rfl⟩
  exact ⟨_,trivial,(p.step_form.read t x).symm⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
