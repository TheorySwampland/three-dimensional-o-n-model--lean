module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Lower
import Mathlib.Tactic.Linarith

/-! The free boxes are exhausted separately for each fixed sink.
All the finitely many comparisons for a given pair of windows hold
on one and the same graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeLaw)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

/-- First take the volume limit at each sink, then send its index to infinity. -/
abbrev boxes : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

/-- Free law at the volume coordinate of the iterated filter. -/
abbrev law (p : ℕ × ℕ) := freeLaw betaChi (box p.2)

/-- Normalized first moment reading, including the factor one half. -/
def first (μ : ProbabilityMeasure (SpinConfiguration 2)) (b x : Site) : ℝ :=
  visitMoment μ x b / spinTwoPoint μ b / 2

/-- One orientation of the mixed coefficient gives a lower bound for
the second moment after the vacuum term is removed. -/
def second (μ : ProbabilityMeasure (SpinConfiguration 2)) (b x y : Site) : ℝ :=
  mixed μ y x 0 b / spinTwoPoint μ b / 4 - fourPoint μ y y x x / 2

private theorem tendsto_law (hν : IsFreeBoundaryState betaChi ν) :
    Tendsto (fun r => freeLaw betaChi (box r)) atTop (𝓝 ν) := by
  rw [free_unique hν free_at_chi]
  exact XY.tendsto_freeLaw betaChi_pos.le eventually_subset_box

private theorem denom (hν : IsFreeBoundaryState betaChi ν) (b : Site) :
    spinTwoPoint ν b ≠ 0 := by
  rw [free_unique hν free_at_chi]
  exact (spinTwoPoint_pos betaChi_pos _).ne'

theorem tendsto_first (hν : IsFreeBoundaryState betaChi ν) (b x : Site) :
    Tendsto (fun r => first (freeLaw betaChi (box r)) b x) atTop (𝓝 (first ν b x)) :=
  ((((continuous_visitMoment x b).tendsto _).comp (tendsto_law hν)).div
    (((continuous_spinTwoPoint 2 b).tendsto _).comp (tendsto_law hν))
    (denom hν b)).div_const 2

theorem tendsto_second (hν : IsFreeBoundaryState betaChi ν) (b x y : Site) :
    Tendsto (fun r => second (freeLaw betaChi (box r)) b x y) atTop (𝓝 (second ν b x y)) := by
  have hc : Continuous fun μ => mixed μ y x 0 b := by
    refine (continuous_readCharge (evaluation y ^ 2 / evaluation x ^ 2 *
      (evaluation (0 : Site) / evaluation b))).congr fun μ => ?_
    simp only [readCharge, mixed, sq]
    rfl
  exact (((hc.tendsto _ |>.comp (tendsto_law hν)).div
    (((continuous_spinTwoPoint 2 b).tendsto _).comp (tendsto_law hν))
    (denom hν b)).div_const 4).sub
      ((((continuous_fourPoint y y x x).tendsto _).comp (tendsto_law hν)).div_const 2)

theorem fourPoint_kernel (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    fourPoint ν y y x x = Charge.kernel ν (y-x) := by
  rw [← Charge.integral_kernel hν]
  simp only [fourPoint, sq, div_mul_div_comm]

variable {b : ℕ → Site} {x y : Site} {a : ℝ}

theorem Remote.eventually_first (hb : Remote ν b) (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P) (hx : P x ≤ a) :
    ∀ᶠ p in boxes, first (law p) (b p.1) x < a := by
  have ht := ((hp x).comp hb.escape).div_const 2
  rw [← free_unique hν free_at_chi] at ht
  rw [eventually_curry_iff]
  filter_upwards [ht.eventually (gt_mem_nhds (show P x / 2 < a by
    linarith only [hx,hp.pos x]))] with n hn
  exact (tendsto_first hν (b n) x).eventually (gt_mem_nhds hn)

theorem Remote.eventually_second (hb : Remote ν b) (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P)
    (hx : P x ≤ a) (hxy : P (x-y) ≤ a) (hyx : P (y-x) ≤ a)
    (hG : 8 * twoPoint ν (y-x) ≤ twoPoint ν x)
    (hk : 8 * a^2 < Charge.kernel ν (y-x)) :
    ∀ᶠ p in boxes, Charge.kernel ν (y-x) / 2 < second (law p) (b p.1) x y := by
  rw [eventually_curry_iff]
  filter_upwards [hb.eventually_mixed hν hp hx hxy hyx hG hk] with n hn
  refine (tendsto_second hν (b n) x y).eventually (lt_mem_nhds ?_)
  rw [second, fourPoint_kernel hν, ← Threshold.twoPoint_eq]
  linarith only [hn]

/-- Keep the first- and second-moment inequalities on the same graph. -/
theorem Remote.eventually_window (hb : Remote ν b) (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P) {E F S : Finset Site} (hE : E ⊆ S)
    (hv : ∀ x ∈ S, P x ≤ a)
    (hd : ∀ x ∈ E, ∀ y ∈ F, P (x-y) ≤ a ∧ P (y-x) ≤ a)
    (hG : ∀ x ∈ E, ∀ y ∈ F, 8 * twoPoint ν (y-x) ≤ twoPoint ν x)
    (hk : ∀ x ∈ E, ∀ y ∈ F, 8 * a^2 < Charge.kernel ν (y-x)) :
    ∀ᶠ p in boxes, (∀ x ∈ S, first (law p) (b p.1) x < a) ∧
      ∀ x ∈ E, ∀ y ∈ F, Charge.kernel ν (y-x) / 2 < second (law p) (b p.1) x y := by
  refine Eventually.and ((eventually_all_finset S).mpr fun x hx =>
    hb.eventually_first hν hp (hv x hx)) ((eventually_all_finset E).mpr fun x hx =>
      (eventually_all_finset F).mpr fun y hy => ?_)
  exact hb.eventually_second hν hp (hv x (hE hx)) (hd x hx y hy).1 (hd x hx y hy).2
    (hG x hx y hy) (hk x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
