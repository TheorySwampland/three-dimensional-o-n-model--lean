module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Period

/-! The magnetic experiment supplies monotonicity on quiet orbits.
A two-mesh test is needed only when the measured profile is already
an exact power with dimension in the strict magnetic interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory
open Critical.Interaction (Scales)
open Equator.Rigid (axialReading)

variable {S : LatticeFamily} {η c C : ℝ} {ρ : Measure ℝ} {w : ℝ → ℝ}
    {q : FieldLaw 2 → ℝ → ℝ} {Z A : FieldLaw 2 → ℝ}

def Powers (S : LatticeFamily) (q : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ) : Prop :=
  ∀ P ∈ family S, Quiet q Z P → ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 →
    (∀ t > (0:ℝ), profile P t = t ^ (-2*Δ)) → Balance S P Δ

structure TraceTests (S : LatticeFamily) (q : FieldLaw 2 → ℝ → ℝ) (Z A : FieldLaw 2 → ℝ) :
    Prop where
  continuous : ContinuousOn A (family S)
  zero : ∀ Y ∈ family S, A Y = 0 ↔ ∃ Δ : ℝ, Scales Y Δ
  spectrum : ∀ Y ∈ family S, Quiet q Z Y →
    Nonempty (Equator.Law.Trace.AxisSpectrum (fun t => A (action t Y)))

theorem Experiment.axisReading [SFinite ρ] (a : Experiment S ρ w q Z)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hp : Powers S q Z) (ht : TraceTests S q Z A) :
    AxisReading S q Z (axialReading ρ w) A 1 := by
  refine ⟨one_pos,a.continuous hS hg hη hc hC,
    fun Y hY hh => a.mono hS hg hη hc hC hY hh zero_le_one,?_,
    ht.continuous,ht.zero,ht.spectrum⟩
  intro Y hY hh he
  obtain ⟨hl,hu,_,hk⟩ := a.power hS hg hη hc hC hY hh one_pos he
  have hm := hp Y hY hh _ (by linarith only [hl,hη]) (by linarith only [hu,hη]) hk
  exact ⟨_,hm.scales hS hg hη hc hC hY hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
