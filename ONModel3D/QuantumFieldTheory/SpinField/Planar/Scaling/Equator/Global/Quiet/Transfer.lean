module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sample

/-! The fixed-mesh passage uses a single pole and pairs of equal
additions on bases of positive length. No separate limiting entropy
is needed for any one of the individual arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop

/-- The physical table at a fixed radius ratio. -/
def field (J : ℝ → ℝ) (K : ℕ → ℕ → ℝ → ℝ) (m : ℕ) (κ : ℝ) : ℝ :=
  reading (J κ) (fun k => K m k κ) m

/-- A fixed test, on one realization of a quiet field. Both integrals
use the probability measure on ratios selected for this experiment. -/
structure Transfer (S : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ)
    (T : ℝ) (n : ℕ) (t : ℕ → ℝ) (J : ℝ → ℝ) (K : ℕ → ℕ → ℝ → ℝ) : Prop where
  pole : Integrable J ρ.toMeasure
  charge : ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → k + 2 ≤ 12*m → Integrable (K m k) ρ.toMeasure
  base : Tendsto (fun i => Probe.test ρ T n (t i) (Ratio.pole S)) atTop
    (𝓝 (Ratio.mass T n * ∫ κ, J κ ∂ρ.toMeasure))
  limit : ∀ᶠ m in atTop, ∀ k : ℕ, 0 < k → k + 2 ≤ 12*m →
    Tendsto (fun i => Probe.test ρ T n (t i) (fun R r => twin S (R+r) r m k)) atTop
      (𝓝 (Ratio.mass T n * ∫ κ, K m k κ ∂ρ.toMeasure))

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}
    {M T q : ℝ} {n : ℕ} {t v : ℕ → ℝ} {J : ℝ → ℝ} {K : ℕ → ℕ → ℝ → ℝ}

namespace Transfer

theorem integrable (h : Transfer S ρ T n t J K) :
    ∀ᶠ m in atTop, Integrable (field J K m) ρ.toMeasure :=
  h.charge.mono fun _ hm => integrable_reading h.pole hm

theorem measured (h : Transfer S ρ T n t J K) (hb : SiteBound S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2) :
    ∀ᶠ j in atTop, Tendsto (sampled S ρ T n t j) atTop
      (𝓝 (Ratio.mass T n * ∫ κ, field J K (j+5) κ ∂ρ.toMeasure)) := by
  have hstep : Tendsto (fun j : ℕ => j + 5) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j 5) tendsto_id
  filter_upwards [hstep.eventually h.limit, hstep.eventually h.charge] with j hj hi
  have hv : (∫ κ, field J K (j+5) κ ∂ρ.toMeasure) =
      reading (∫ κ, J κ ∂ρ.toMeasure)
        (fun k => ∫ κ, K (j+5) k κ ∂ρ.toMeasure) (j+5) :=
    integral_reading h.pole hi
  rw [hv, reading_mul]
  refine (tendsto_reading h.base hj).congr fun i => ?_
  exact (test_reading hb hρ (by omega : 0 < j+5) T n (t i)).symm

/-- The normalization on the fixed time test cancels from the final
mean. The time test need not concentrate near any single time. -/
theorem average (h : Transfer S ρ T n t J K) (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2)
    (hx : Probe.Costs S ρ t T n) (hm : 0 < Ratio.mass T n)
    (hp : Aligned (middle S ρ T n t) (fun i => Ratio.mass T n * (2 * v i)))
    (hv : Tendsto v atTop (𝓝 q)) :
    Tendsto (fun m => ∫ κ, field J K m κ ∂ρ.toMeasure) atTop (𝓝 (2*q)) :=
  average_limit hs hρ hx hm (hp.limit ((hv.const_mul _).const_mul _)) (h.measured hs.site hρ)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
