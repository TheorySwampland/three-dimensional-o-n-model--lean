module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact

/-! Every fixed physical length has an undivided arm reading on each
magnetic cluster law. Subtract the strip reading only after taking
the two positive-length limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open Critical NonGaussian
open Selection.Speed (spacing)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {F : Finset Sweep.Site → ℝ} {b : ℝ} {Z : FieldLaw 2 → ℝ}

def probe (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest) :=
  law ν S (probeUnit ν S p) ∘ spacing

theorem finite_arms (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : StripEntropy F b) (ha : Sublinear F)
    (hj : ∀ v w, 0 < v → 0 < w → Determined (probe ν S p) (clusterLaws ν S p) (joint F v w)) :
    ∃ f : ℝ → FieldLaw 2 → ℝ,
      ∀ v > 0, StripReading (probe ν S p) (clusterLaws ν S p) (Tube.arm F v) (f v) := by
  classical
  choose! f hf using (fun v hv => arms (probe_trajectory hν hS hp) hs ha hj v hv)
  exact ⟨f,hf⟩

theorem of_strip {f : ℝ → FieldLaw 2 → ℝ}
    (hf : ∀ v > 0, StripReading (probe ν S p) (clusterLaws ν S p) (Tube.arm F v) (f v))
    (hz : StripReading (probe ν S p) (clusterLaws ν S p) (Tube.reading F) Z) :
    Potential.ArmLimit ν S p (fun v t => Tube.arm F v t / v) (Tube.reading F)
      (fun n P => f (Window.arm n) P / Window.arm n - Z P) := by
  intro a P ha hP n
  let t : ℕ → ℝ := fun j => -log (a j).val
  have ht : Tendsto t atTop atTop := Selection.Speed.tendsto_neg_log ha
  have hy : Tendsto (probe ν S p ∘ t) atTop (𝓝 P) := by
    simpa only [probe,t,Function.comp_def,Selection.Speed.spacing_neg_log] using hP
  have hk : P ∈ clusterLaws ν S p := ⟨a,ha,hP⟩
  exact ((hf (Window.arm n) (exp_pos _) P hk t ht hy).div_const _).sub (hz P hk t ht hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
