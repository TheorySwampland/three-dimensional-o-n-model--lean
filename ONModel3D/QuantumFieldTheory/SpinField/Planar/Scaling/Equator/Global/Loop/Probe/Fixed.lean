module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact

/-! At a stationary orbit the time shift drops out of the limit.
The pressure impulse less one cap then agrees exactly with the
corresponding integer loop integrated in the radius ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Critical NonGaussian
open Selection.Speed (spacing)
open Potential (cutoff cutoff_range)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {I : Set ℝ} {F : Finset Sweep.Site → ℝ} {M T : ℝ} {ρ : ProbabilityMeasure ℝ}
    {P : FieldLaw 2}

theorem positive_mass : ∃ n, 0 < Ratio.mass 1 n := by
  have h := Potential.tested_limit (f := fun _ => (1:ℝ)) (T := 1)
    zero_le_one intervalIntegrable_const
  simp only [mul_one,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  obtain ⟨n,hn⟩ := (h.eventually_const_lt zero_lt_one).exists
  exact ⟨n,by simpa only [Potential.tested,mul_one,Ratio.mass] using hn⟩

theorem fixed_mean (g : FieldLaw 2 → ℝ → ℝ)
    (hP : P ∈ fixed (clusterLaws ν S p) (Orbit.timeAct p)) (hT : 0 < T) (n : ℕ) :
    mean ρ T n (target p g P) = Ratio.mass T n * ∫ κ, g P κ ∂ρ.toMeasure := by
  simp only [mean,target,hP.2,product,Ratio.mass,intervalIntegral.integral_of_le hT.le]
  exact integral_prod_mul (cutoff T n) (g P)

namespace Readout

variable (H : Readout ν S p F I) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hs : StripEntropy F M) (hc : IsCompact I)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I)

theorem fixed_test (hP : P ∈ fixed (clusterLaws ν S p) (Orbit.timeAct p))
    (hT : 0 < T) (n j : ℕ) :
    let E := (H.family hν hS hp hs hc hρ).experiment hν hS hp
    Integrable (H.circle (j+5) P) ρ.toMeasure ∧
      Ratio.mass T n * (∫ κ, H.circle (j+5) P κ ∂ρ.toMeasure) =
        E.impulse T n P - E.cap T n j P := by
  obtain ⟨t,ht,hl⟩ := ((probe_trajectory hν hS hp).mem P).mp hP.1
  have hj : 0 < j+5 := by omega
  constructor
  · have hi := ((H.measure ht hl).continuous hs.site hj).integrableOn_compact
      (μ := ρ.toMeasure) hc
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hρ] at hi
    exact hi
  have h₁ := (H.tracks_value hs.site hj).limit hν hS hp hc hρ ht hl T n
    (fun s => value_observed F (observed_inner (H.support hρ) T s) (observed_scale ..) _)
  rw [fixed_mean _ hP hT] at h₁
  exact tendsto_nhds_unique h₁ (H.net_limit hν hS hp hs hc hρ ht hl T n j)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
