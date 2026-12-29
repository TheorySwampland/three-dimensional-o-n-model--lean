module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Column
import Mathlib.Tactic.Linarith

/-! Match one time test on a quiet realization. The mesh index j
denotes the integer circle with j + 5 slots per eighth-turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop

/-- Keep both the time test and the common lattice placement fixed. -/
def sampled (S : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ) (T : ℝ) (n : ℕ)
    (t : ℕ → ℝ) (j i : ℕ) :=
  Probe.test ρ T n (t i) (fun R r => Lattice.value S R r (j+5))

/-- The same pole with the central pressure subtracted. -/
def middle (S : Finset Sweep.Site → ℝ) (ρ : ProbabilityMeasure ℝ) (T : ℝ) (n : ℕ)
    (t : ℕ → ℝ) (a : ℝ) (i : ℕ) :=
  Probe.test ρ T n (t i) (Probe.impulse S) -
    Probe.test ρ T n (t i) (fun R r => Probe.central S R r a)

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}
  {T M : ℝ} {n : ℕ} {t : ℕ → ℝ}

private theorem angles : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Icc 0 (π/2) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos pi_pos))] with a ha hb
  exact ⟨(show 0 < a from ha).le, (show a < π/2 from hb).le⟩

theorem comparison (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2) (h : Probe.Costs S ρ t T n) :
    Comparison (sampled S ρ T n t) (middle S ρ T n t) := by
  constructor
  · intro i j k hjk
    dsimp only [sampled]
    rw [← Probe.test_identity S hρ, ← Probe.test_identity S hρ]
    exact sub_le_sub_left (Probe.test_order hs hρ T n (t i) hjk) _
  · filter_upwards [angles, h.middle] with a ha he ε hε
    obtain ⟨j, hj⟩ := he _ hε
    refine ⟨j, ?_⟩
    filter_upwards [hj] with i hi
    unfold sampled middle
    rw [← Probe.test_identity S hρ]
    linarith only [hi, (Probe.test_compare hs hρ T n (t i) ha j).1]
  · intro j
    obtain ⟨C, hC⟩ := h.tips j
    refine ⟨C, ?_⟩
    filter_upwards [angles, hC] with a ha he
    filter_upwards [he] with i hi
    unfold sampled middle
    rw [← Probe.test_identity S hρ]
    linarith only [hi, (Probe.test_compare hs hρ T n (t i) ha j).2]

/-- One can first compare with the moving table value, before
knowing its limiting height. -/
theorem Aligned.limit {P : ℝ → ℕ → ℝ} {v : ℕ → ℝ} {q : ℝ}
    (h : Aligned P v) (hv : Tendsto v atTop (𝓝 q)) : Aligned P (fun _ => q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with a ha
  filter_upwards [ha, Metric.tendsto_nhds.mp hv _ (half_pos hε)] with i hi hj
  rw [Real.dist_eq] at hj
  exact (abs_sub_le _ (v i) _).trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

/-- The time weight may be unnormalized and may have arbitrarily small
fixed support. The limit for a fixed mesh concerns only the total. -/
theorem average_limit {V : ℕ → ℝ} {q : ℝ} (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2)
    (h : Probe.Costs S ρ t T n) (hm : 0 < Ratio.mass T n)
    (hp : Aligned (middle S ρ T n t) (fun _ => Ratio.mass T n * (2 * q)))
    (hv : ∀ᶠ j in atTop, Tendsto (sampled S ρ T n t j) atTop
      (𝓝 (Ratio.mass T n * V (j+5)))) :
    Tendsto V atTop (𝓝 (2*q)) := by
  have hl := (comparison hs hρ h).calibrate hp
    (L := fun j => Ratio.mass T n * V (j+5)) hv tendsto_const_nhds
  have hh := hl.div_const (Ratio.mass T n)
  rw [mul_div_cancel_left₀ _ hm.ne'] at hh
  apply (tendsto_add_atTop_iff_nat 5).mp
  exact hh.congr fun j => mul_div_cancel_left₀ _ hm.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
