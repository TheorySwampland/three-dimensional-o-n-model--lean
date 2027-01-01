module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Ratio

/-! First take the lattice limit along the chosen sequence, then
shrink its sensor. No convergence rate for the underlying law is
assumed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ : ℝ} {t : ℕ → ℝ} {s L : ℝ}

theorem mass_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (h₀ : 0 < s) (hL : side s ≤ L) :
    Tendsto (fun i => mass (t i) (cap hν (t i) h₀ hL) / capVolume s L)
      atTop (𝓝 (massRatio Δ s L)) := by
  obtain ⟨w,hw,η,_,hη,_,hb⟩ := window_accuracy hν hS hp hQ hs ht hl h₀ hL one_pos
  rw [← pole_mass Δ h₀ hL]
  exact (changing_mass ht (fun i => (cap_window hν h₀ hL (t i)).1)
    (pole_window Δ h₀ hL).1 hw.1 hη hb).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
