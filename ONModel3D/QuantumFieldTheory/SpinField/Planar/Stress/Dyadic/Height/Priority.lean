module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Palm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Inversion

/-! # A typical report and its independent continuous priority

The counted cell law records both marks relative to the selected
report. The displacement used to reindex priorities can therefore be
random without biasing their joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open Root (Frame)

def tableLaw : ProbabilityMeasure Table := ⟨uniform, inferInstance⟩

def recenter (i : Site) (b : Table) : Table := fun j => b (i + j)

theorem recenter_preserving (i : Site) :
    MeasurePreserving (recenter i) uniform uniform :=
  ⟨Measurable.of_eval fun j => measurable_pi_apply (i+j),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => (volume : Measure unitInterval))
      (f := fun j => i+j) (Equiv.addLeft i).injective⟩

theorem measurable_recenter :
    Measurable fun p : Site × Table => recenter p.1 p.2 :=
  measurable_from_prod_countable_right fun i => (recenter_preserving i).measurable

def record (k : ℕ) (D : ℝ) (L : Frame) (p : Ordered × Site) : Ordered :=
  ((L.position p.1.1.1 p.2, shift k D p.2 p.1.1.2), recenter p.2 p.1.2)

theorem ordered_origin_law {L : Frame} (h : L.Wide) (k : ℕ) (D : ℝ) :
    Root.Palm orderedLaw.toMeasure (fun p => L.cellLabels p.1.1 0)
      L.intensity orderedLaw (record k D L) := by
  have : SFinite law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  refine (origin_law h k D).skew tableLaw tableLaw (fun p => recenter p.2) ?_
    (fun p => recenter_preserving p.2)
  exact measurable_recenter.comp (measurable_fst.snd.prodMk measurable_snd)

theorem record_level (k : ℕ) (D : ℝ) (L : Frame) (p : Ordered × Site) (i : Site) :
    level k D (record k D L p).1.2 i = level k D p.1.1.2 (p.2 + i) :=
  level_shift k D p.2 p.1.1.2 i

theorem record_priority (k : ℕ) (D : ℝ) (L : Frame) (p : Ordered × Site) (i : Site) :
    (record k D L p).2 i = p.1.2 (p.2 + i) := rfl

theorem priority_preserving :
    MeasurePreserving (fun p : Ordered => p.2) orderedLaw.toMeasure uniform := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  exact measurePreserving_snd

theorem ordered_ae_injective :
    ∀ᵐ p ∂orderedLaw.toMeasure, Function.Injective p.2 :=
  priority_preserving.quasiMeasurePreserving.ae ae_injective

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
