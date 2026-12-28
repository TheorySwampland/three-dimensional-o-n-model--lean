module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Measurement

/-! Pass the mesh limit through the complete product test. The
compact bound is proved for each fixed reading, with its threshold
allowed to depend on the realization. -/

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
    {I : Set ℝ} {G : ℝ → ℝ → ℝ} {g : FieldLaw 2 → ℝ → ℝ}
    {t : ℕ → ℝ} {P : FieldLaw 2} {ρ : ProbabilityMeasure ℝ}

theorem Tracks.limit (h : Tracks ν S p I G g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hc : IsCompact I)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 P))
    (T : ℝ) (n : ℕ)
    (hg : ∀ s, Observed (product ρ T) (fun z => G (inner s z) (scale s z))) :
    Tendsto (fun j => test ρ T n (t j) G) atTop (𝓝 (mean ρ T n (target p g P))) := by
  obtain ⟨D,hD⟩ := h.bounded hν hS hp hc ht hl T
  unfold test mean
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (.of_forall fun j => (weighted (hg (t j)) n).aestronglyMeasurable) _ (integrable_const D)
  · filter_upwards [supports hρ T] with z hz
    have hu : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
    exact (h.moving hν hS hp ht hl hz.2 hu (fun _ => hz.2)).const_mul _
  filter_upwards [hD] with j hj
  filter_upwards [supports hρ T] with z hz
  rw [norm_mul,Real.norm_of_nonneg (cutoff_range T n z.1).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_range T n z.1).2).trans (hj z hz)

def Tracks.measurement (h : Tracks ν S p I G g) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hc : IsCompact I)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ I)
    (T : ℝ) (n : ℕ)
    (hg : ∀ s, Observed (product ρ T) (fun z => G (inner s z) (scale s z))) :
    Potential.Pressure.Measurement ν S p where
  mesh a := test ρ T n (-log a.val) G
  field P := mean ρ T n (target p g P)
  limit a P ha hl := by
    have hy : Tendsto (fun j => Scaling.law ν S (probeUnit ν S p)
        (spacing (-log (a j).val))) atTop (𝓝 P) := by
      simpa only [Selection.Speed.spacing_neg_log] using hl
    exact h.limit hν hS hp hc hρ (Selection.Speed.tendsto_neg_log ha) hy T n hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
