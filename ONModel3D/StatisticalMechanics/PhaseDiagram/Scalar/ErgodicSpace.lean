module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Word
public import Mathlib.MeasureTheory.Measure.Prod

/-! Four-state edge records and joint translations, scalar-phase/README.md §2.4. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Topology

def cylinder (S : Finset LatticeBond) (a : ↥S → Digit) : Set Line :=
  {ω | ∀ i : ↥S, ω i.val = a i}

def shiftLine (z : Site) (ω : Line) : Line := ω ∘ moveEdge z

abbrev Net := Line × Line

def shiftNet (z : Site) (ω : Net) : Net := (shiftLine z ω.1, shiftLine z ω.2)

theorem cylinder_eq (S : Finset LatticeBond) (a : ↥S → Digit) :
    cylinder S a = S.restrict (π := fun _ : LatticeBond => Digit) ⁻¹' {a} := by
  ext ω
  exact funext_iff.symm

theorem measurableSet_cylinder (S : Finset LatticeBond) (a : ↥S → Digit) :
    MeasurableSet (cylinder S a) := by
  rw [cylinder_eq]
  exact S.measurable_restrict (measurableSet_singleton a)

theorem measurable_shiftLine (z : Site) : Measurable (shiftLine z) :=
  Measurable.of_eval fun i => measurable_pi_apply (moveEdge z i)

theorem measurable_shiftNet (z : Site) : Measurable (shiftNet z) :=
  ((measurable_shiftLine z).comp measurable_fst).prodMk
    ((measurable_shiftLine z).comp measurable_snd)

theorem shiftNet_preserving {μ ν : Measure Line} [SFinite ν]
    {z : Site} (hμ : MeasurePreserving (shiftLine z) μ μ)
    (hν : MeasurePreserving (shiftLine z) ν ν) :
    MeasurePreserving (shiftNet z) (μ.prod ν) (μ.prod ν) := by
  refine ⟨measurable_shiftNet z, ?_⟩
  change (μ.prod ν).map (Prod.map (shiftLine z) (shiftLine z)) = _
  rw [← Measure.map_prod_map μ ν hμ.measurable hν.measurable, hμ.map_eq, hν.map_eq]

def LineMixing (μ : Measure Line) : Prop :=
  ∀ (S : Finset LatticeBond) (a : ↥S → Digit) (T : Finset LatticeBond) (b : ↥T → Digit),
    Tendsto (fun z => μ.real (cylinder S a ∩ shiftLine z ⁻¹' cylinder T b))
      cofinite (𝓝 (μ.real (cylinder S a) * μ.real (cylinder T b)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
