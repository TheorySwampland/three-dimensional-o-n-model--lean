module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Family

/-! The two physical error estimates suffice for the two orders of
angular truncation. The endpoint constant may depend on the short
arc, but the central comparison chooses the arc after the opening. -/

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
    {t : ℕ → ℝ} {n : ℕ}

structure Costs (F : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ)
    (t : ℕ → ℝ) (T : ℝ) (n : ℕ) : Prop where
  middle : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ε > (0:ℝ), ∃ j : ℕ,
    ∀ᶠ i in atTop, test ρ T n (t i) (fun R r => omitted F R r a j) ≤ ε
  tips : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∀ᶠ i in atTop, test ρ T n (t i) (fun R r => edges F R r a j) ≤ C*a

private theorem small : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Icc 0 (π/2) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos pi_pos))] with a ha hb
  exact ⟨(show 0 < a from ha).le,(show a < π/2 from hb).le⟩

def Readout.truncation (H : Readout ν S p F I) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hs : StripEntropy F M) (hc : IsCompact I)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I) (ha : Costs F ρ t T n) :
    (H.family hν hS hp hs hc hρ).Truncation t T n where
  value a i := test ρ T n (t i) (fun R r => central F R r a)
  central := by
    filter_upwards [small,ha.middle] with a ha' hx ε hε
    obtain ⟨j,hj⟩ := hx ε hε
    refine ⟨j,?_⟩
    filter_upwards [hj] with i hi
    rw [Readout.cap_mesh]
    exact (test_compare hs (H.support hρ) T n (t i) ha' j).1.trans (add_le_add le_rfl hi)
  ends j := by
    obtain ⟨C,hc'⟩ := ha.tips j
    refine ⟨C,?_⟩
    filter_upwards [small,hc'] with a ha' hx
    filter_upwards [hx] with i hi
    rw [Readout.cap_mesh]
    exact (test_compare hs (H.support hρ) T n (t i) ha' j).2.trans (add_le_add le_rfl hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
