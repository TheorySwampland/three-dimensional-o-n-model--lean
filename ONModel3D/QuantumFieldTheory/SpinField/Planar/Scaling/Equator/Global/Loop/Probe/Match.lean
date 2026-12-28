module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Distribution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Loop

/-! For the weighted latitude experiment just one ratio law is
needed. No two-opening rate bound enters: the integral with this
law is exactly the integral of the vacuum term. -/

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
open Potential (Contact Reads Delay Trace Shoulder)
open Ratio (radius)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {I : Set ℝ} {F : Finset Sweep.Site → ℝ} {M q : ℝ} {P : FieldLaw 2}
    {V : ℕ → ℝ → ℝ → ℝ} {t b : ℕ → ℝ} {ρ : ProbabilityMeasure ℝ}
    {η : ℝ × ℝ → ℝ} {A : Shoulder} {D : Delay}

theorem constant_trace (q : ℝ) : Trace (fun _ => q) (fun _ => 0) |q| :=
  ⟨fun _ => le_rfl,fun _ => le_rfl,fun _ _ => intervalIntegrable_const,fun _ => by simp⟩

theorem constant_report (E : Potential.Experiment (clusterLaws ν S p))
    (hq : E.Reports D P (fun _ => q) (fun _ => 0)) (n : ℕ) :
    Tendsto (fun j => E.reading 1 n j P) atTop (𝓝 (Ratio.mass 1 n * q)) := by
  have hm : D.signal (fun _ => q) (fun _ => 0) = fun _ => q := by
    funext s
    rw [Delay.signal,D.average_const,mul_zero,sub_zero]
  have ht := hq _ zero_lt_one n
  rw [hm,Potential.tested,intervalIntegral.integral_mul_const] at ht
  exact ht

namespace Readout

variable (H : Readout ν S p F I) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hs : StripEntropy F M) (hc : IsCompact I)

theorem constant_average (hP : P ∈ fixed (clusterLaws ν S p) (Orbit.timeAct p))
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I)
    (hq : ((H.family hν hS hp hs hc hρ).experiment hν hS hp).Reports D P
      (fun _ => q) (fun _ => 0)) :
    Tendsto (fun n => ∫ κ, H.circle n P κ ∂ρ.toMeasure) atTop (𝓝 (2*q)) := by
  obtain ⟨n,hn⟩ := positive_mass
  have ht := ((constant_report _ hq n).const_mul (2:ℝ)).div_const (Ratio.mass 1 n)
  rw [show 2 * (Ratio.mass 1 n * q) / Ratio.mass 1 n = 2*q by field_simp] at ht
  apply (tendsto_add_atTop_iff_nat 5).mp
  refine ht.congr fun j => ?_
  have hi := (H.fixed_test hν hS hp hs hc hρ hP zero_lt_one n j).2
  rw [Potential.Experiment.reading,← hi]
  field_simp

theorem vacuum (hP : P ∈ fixed (clusterLaws ν S p) (Orbit.timeAct p))
    (hw : Weight η) (hn : 0 ≤ η) (hi : MapsTo radius (tsupport η) I)
    (hq : ((H.family hν hS hp hs hc (supported hw hn hi hc.measurableSet)).experiment hν hS hp).Reports
      D P (fun _ => q) (fun _ => 0)) :
    Tendsto (fun n => ∫ z, η z * H.circle n P (radius z)) atTop (𝓝 (2*q)) := by
  have hρ := supported hw hn hi hc.measurableSet
  have ha := H.constant_average hν hS hp hs hc hP hρ hq
  apply (tendsto_add_atTop_iff_nat 5).mp
  exact ((tendsto_add_atTop_iff_nat 5).mpr ha).congr fun j =>
    transfer hw hn (H.fixed_test hν hS hp hs hc hρ hP zero_lt_one 0 j).1

theorem report_of_loop (hP : P ∈ clusterLaws ν S p)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P))
    (hm : ∀ k, Measurable (Function.uncurry (V k))) (hr : Reads V t (fun _ => q))
    (hb : Tendsto b atTop (𝓝[>] (0:ℝ)))
    (h : ∀ T > (0:ℝ), ∀ n, ∃ w : Costs F ρ t T n,
      Nonempty (Potential.Pressure.Loop
        ((H.truncation hν hS hp hs hc hρ w).pressure hν hS hp ht hl) A V b t (fun _ => 0))) :
    ((H.family hν hS hp hs hc hρ).experiment hν hS hp).Reports A.delay P
      (fun _ => q) (fun _ => 0) := by
  have ha : Potential.Pressure.Agreement ((H.family hν hS hp hs hc hρ).experiment hν hS hp)
      A V b t P (fun _ => 0) := by
    refine Potential.Pressure.agreement_of_loop (fun _ _ => intervalIntegrable_const) ?_
    intro T hT n
    obtain ⟨w,hw⟩ := h T hT n
    exact ⟨_,hw⟩
  exact (ha.contact hb (σ := id) tendsto_id hm (constant_trace q) hr).reports hP hm
    (constant_trace q) hr

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
