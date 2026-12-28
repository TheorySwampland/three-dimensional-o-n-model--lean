module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Terminal

/-! Read every stationary forecast on the same terminal probability
space from its finite unconditioned fiber equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker MeasureTheory WordJet

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t : Table} {q : Ω → t.Ω} {Y O : t.I → MeasurableSpace Ω} {f : t.I → Ω → ℝ}
    {u : t.I → ℝ} {δ : ℝ}

/-- An unconditioned identity in each fiber of a last ring. Here f
is the true sphere reading in raw units. Its fiber integral is the
joint marked probability by the sphere Markov property. -/
def Observed (μ : Measure Ω) (t : Table) (q : Ω → t.Ω)
    (Y : t.I → MeasurableSpace Ω) (f : t.I → Ω → ℝ) (u : t.I → ℝ) : Prop :=
  ∀ i ∈ t.legs, ∃ (I : Type) (_ : Fintype I) (key : Ω → I) (v : I → ℝ),
    Y i = MeasurableSpace.comap key ⊤ ∧
    ((fun x => (t.leg (q x) i).F) =ᵐ[μ] v ∘ key) ∧
    ∀ j, (∫ x in {x | key x = j}, f i x ∂μ) = √(u i) * μ.real {x | key x = j} * v j

theorem Observed.read (h : Observed μ t q Y f u) (hr : Ring μ Y O f 1 δ)
    (hu : ∀ i ∈ t.legs, 0 < √(u i)) :
    Reads μ t q (predict μ Y (normalized u f)) := by
  intro i hi
  obtain ⟨I,hI,key,v,hY,hv,he⟩ := h i hi
  have hf : MemLp (f i) 2 μ := MemLp.of_bound
    (hr.measured i).aestronglyMeasurable 1 (hr.bound i)
  exact hv.trans (conditional (hr.inside i) hY (hu i hi) (hf.integrable (by norm_num)) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
