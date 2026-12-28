module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Frame

/-! # Joint translation of the report grid and its height layer

Shifting the observation cell changes the private height labels by the
integer carry. The shift depends on the old public offset but preserves
the entire joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open Root (Frame)

variable (k : ℕ) (D : ℝ) (L : Frame) (u : Site)

def rebase (p : Point 2 × Label) : Point 2 × Label :=
  (Frame.move L u p.1, shift k D (-(Frame.carry L u p.1)) p.2)

theorem rebase_level (p : Point 2 × Label) (i : Site) :
    level k D (rebase k D L u p).2 i =
      level k D p.2 ((Frame.labels L u p.1).symm i) := by
  simp only [rebase,level_shift]
  rfl

theorem measurable_shift :
    Measurable (fun p : Site × Label => shift k D p.1 p.2) :=
  measurable_from_prod_countable_right fun j => (preserving_shift k D j).measurable

theorem preserving_rebase :
    MeasurePreserving (rebase k D L u)
      (offsetLaw.toMeasure.prod law.toMeasure) (offsetLaw.toMeasure.prod law.toMeasure) := by
  have : SFinite law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  refine (Frame.preserving_move L u).skew_product
    (g := fun ω b => shift k D (-(Frame.carry L u ω)) b) ?_
    (.of_forall fun _ => (preserving_shift _ _ _).map_eq)
  exact (measurable_shift k D).comp
    (((Frame.measurable_carry L u).comp measurable_fst).neg.prodMk measurable_snd)

theorem labels_level (p : Point 2 × Label) (i : Site) :
    level k D (rebase k D L u p).2 (Frame.labels L u p.1 i) = level k D p.2 i := by
  rw [rebase_level,Equiv.symm_apply_apply]

theorem position_level (p : Point 2 × Label) (i : Site) :
    let j := Frame.labels L u p.1 i
    (Frame.position L (rebase k D L u p).1 j, level k D (rebase k D L u p).2 j) =
      (Frame.position L p.1 i - embed u, level k D p.2 i) :=
  Prod.ext (Frame.position_move L u p.1 i) (labels_level k D L u p i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
