module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Keep a power gain after shrinking a quadratic aperture. The gain pays for the number of joining intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Corner Corner.Thin
open Set Real Filter MeasureTheory Metric
open StatisticalMechanics
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Lower
open Arm.Slot.Step.Jump
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Isolated
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D W' D' w h K : ℝ}
    {X Y B C : Set ℂ}

open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {G : Ground H}

def rate (h : ℝ) := h ^ ((4:ℝ)/3)

theorem rate_pos {h : ℝ} (hh : 0 < h) : 0 < rate h := Real.rpow_pos_of_pos hh _
def RateBoxes (G : Ground H) : Prop :=
  ∀ {w W c ε : ℝ}, 0 < w → w < W → 0 < c → 0 < ε →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), fee G w W (c * h ^ 2) ≤ ENNReal.ofReal (ε*rate h)

theorem rate_boxes [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) :
    RateBoxes G := by
  intro w W c ε hw hW hc hε
  obtain ⟨C,hC,hb⟩ := box_power q hν ht hV hw hW (show (3:ℝ)/4 < 1 by norm_num)
  have hl : Tendsto (fun h : ℝ => c * h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous fun h : ℝ => c * h ^ 2 by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : 0 < h := hh
      exact mul_pos hc (sq_pos_of_pos hh')
  have hu : Tendsto (fun h : ℝ => (C * c ^ ((3:ℝ)/4)) * h ^ ((1:ℝ)/6)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.rpow_const_nhds_zero (show (0:ℝ) < 1/6 by norm_num)).const_mul (C * c ^ ((3:ℝ)/4))
  filter_upwards [self_mem_nhdsWithin,hl.eventually hb,hu.eventually_lt_const hε] with h hh hf he
  have hh' : 0 < h := hh
  refine hf.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right he.le (rate_pos hh').le)))
  rw [Real.mul_rpow hc.le (sq_nonneg _),← Real.rpow_natCast_mul hh'.le,
    show ((2:ℕ):ℝ) * (3/4) = (1:ℝ)/6 + (4:ℝ)/3 by norm_num,Real.rpow_add hh',rate]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
