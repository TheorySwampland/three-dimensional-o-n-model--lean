module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Change

/-! Normalize each localized experiment using its own probability
law. The cap index is always five below the index of the complete
integer loop. A positive time test suffices for all indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Readout

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Critical NonGaussian
open Selection.Speed (spacing)
open Potential (cutoff cutoff_range)
open Potential (Column Source Delay)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {I : Set ℝ} {F : Finset Sweep.Site → ℝ} {M : ℝ} {P : FieldLaw 2}
    {V : ℕ → ℝ → ℝ → ℝ} {δ : FieldLaw 2 → ℝ}
    (H : Readout ν S p F I) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hs : StripEntropy F M) (hc : IsCompact I)

include hν hS hp in
theorem column (Q : Source ν S p δ V) :
    ∃ C, Column (Scaling.law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (Orbit.timeAct p) δ V Q.shoulder.delay Q.experiment C := by
  obtain ⟨C,hC,hd⟩ := Q.bound
  refine ⟨C,hC,Q.order,fun _ hP => Q.arm.lower_orbit hν hS hp hP,?_⟩
  intro t P hP ht hl
  obtain ⟨σ,c,hσ,hr,ha⟩ := Q.column t P hP ht hl
  have hf := Q.arm.trace hν hS hp Q.budget hP (ht.comp hσ) hd hr
  exact ⟨σ,_,hσ,hf,hr,ha.reports hP Q.measurable hf hr⟩

theorem tests (hP : P ∈ fixed (clusterLaws ν S p) (Orbit.timeAct p))
    (h : ∀ κ ∈ I, ∀ U ∈ 𝓝[I] κ,
      ∃ (ρ : ProbabilityMeasure ℝ) (hρ : ∀ᵐ v ∂ρ.toMeasure, v ∈ I)
        (Q : Source ν S p δ V), (∀ᵐ v ∂ρ.toMeasure, v ∈ U) ∧
        Q.experiment = (H.family hν hS hp hs hc hρ).experiment hν hS hp) :
    Ratio.Tests (Scaling.law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (Orbit.timeAct p) δ V P I (fun n => H.circle n P) := by
  intro κ hκ U hU
  obtain ⟨ρ,hρ,Q,hU',he⟩ := h κ hκ U hU
  obtain ⟨C,hcol⟩ := column hν hS hp Q
  rw [he] at hcol
  obtain ⟨n,hn⟩ := positive_mass
  refine ⟨ρ,Q.shoulder.delay,_,C,1,n,(fun j => j+5),id,hρ.and hU',hcol,zero_lt_one,hn,
    tendsto_atTop_mono (fun i => Nat.le_add_right i 5) tendsto_id,tendsto_id,?_⟩
  exact .of_forall fun j => H.fixed_test hν hS hp hs hc hρ hP zero_lt_one n j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Readout
end
