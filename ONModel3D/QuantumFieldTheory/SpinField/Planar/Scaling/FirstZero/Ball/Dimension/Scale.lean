module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Segment.Valid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion

/-! Each magnetic insertion in a mass-preserving dilation contributes
one power of the scale. The two-source parameter is homogeneous of
degree two in the common amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Collision

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {A : Source}

theorem valid_rescale (ha : Valid A) (t : Spacing) : Valid (rescale t A) :=
  fun i => ⟨((ha i).1.comp_smul t.property.ne').smul_left (f := fun _ => t.val ^ 3),
    fun _ => mul_nonneg (pow_nonneg t.property.le _) ((ha i).2 _)⟩

theorem first_rescale (h : Input ν S z μ Δ) (ha : Valid A) (t : Spacing) :
    first μ (rescale t A) = (t.val ^ Δ)^2 * first μ A := by
  have ht := Real.rpow_pos_of_pos t.property Δ
  have he : coefficient μ (rescale t A) = coefficient μ ((t.val ^ Δ) • A) := by
    funext k
    have hm := h.moment_density t (List.replicate k (A 0)) (List.replicate k (A 1))
    simp only [List.map_replicate,List.length_replicate] at hm
    simp only [coefficient,Pi.smul_apply,moment_replicate_smul]
    exact congrArg (fun c : ℂ => c / (k.factorial : ℂ)^2) hm
  have hg : generator μ (rescale t A) = generator μ ((t.val ^ Δ) • A) := by
    funext w
    rw [← series_sq (regular h) (valid_rescale ha t),← series_sq (regular h) (ha.smul ht.le),
      series,series,he]
  exact (congrArg leading hg).trans
    (first_source_smul (continuous_generator (regular h) ha).continuousAt ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
