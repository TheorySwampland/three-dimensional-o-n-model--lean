module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Pulse

/-! Fixed finite arms on the magnetic cluster set. Only measurements
at positive separation and local prices at the two tips and the slit
are needed in addition to the finite boxes and rectangle estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Critical NonGaussian
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {F : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d : ℝ} {Q : FieldLaw 2 → ℝ → ℝ → ℝ → ℝ → Prop}
    {Z : FieldLaw 2 → ℝ → ℝ} {ρ : FieldLaw 2 → ℝ}

def difference (f : ℝ → FieldLaw 2 → ℝ) (Z : FieldLaw 2 → ℝ → ℝ) (n : ℕ) (P : FieldLaw 2) :=
  f (Window.arm n) P / Window.arm n - Z P 2

theorem limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Box F Λ R) (ht : TranslationInvariant F) (hC : 0 ≤ C)
    (hd : 0 < d) (ha : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d)
    (hb : Buffer.Tips F) (hc : Buffer.Slit F)
    (he : Exterior (probe ν S p) (clusterLaws ν S p) F)
    (hq : ∀ P ∈ clusterLaws ν S p, Tube.Magnetic (Q P) (Z P) (ρ P))
    (hr : Rectangle ν S p F Q Z) :
    ∃ f, Table ν S p F f ∧ Potential.ArmLimit ν S p
      (fun v s => Tube.arm F v s / v) (Tube.reading F) (difference f Z) := by
  obtain ⟨f,hf⟩ := table hν hS hp h ht hC ha hb hc he
  exact ⟨f,hf,of_strip hf (strip hν hS hp h ht hC hd ha hq hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
