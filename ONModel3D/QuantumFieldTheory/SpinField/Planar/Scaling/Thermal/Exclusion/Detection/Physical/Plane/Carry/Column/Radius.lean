module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Contour

/-! A countable family of radii suffices to control the point
prices at every physical radius. A finite list of mesh requirements
may therefore grow as slowly as necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (predictionComparison prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel (Experiment Marks)
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular step localAction)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open scoped Classical Topology

namespace Flux

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {A B C D L r s q ε : ℝ} {p d e : ℕ} {X Y W : ι → Probe}
    {T : Fin 3 → ι → Probe} {f : Point 2 → ℝ}

def aperture (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem aperture_pos (n : ℕ) : 0 < aperture n := by
  unfold aperture
  positivity

theorem aperture_le (n : ℕ) : aperture n ≤ 1 :=
  (div_le_one (by positivity)).mpr (le_add_of_nonneg_left n.cast_nonneg)

theorem aperture_limit : Tendsto aperture atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem aperture_small (hr : 0 < r) : ∃ n, aperture n < r :=
  (aperture_limit.eventually_lt_const hr).exists

theorem aperture_cover (hr : 0 < r) (hu : r ≤ 1) :
    ∃ n, aperture n ≤ r ∧ r ≤ 2*aperture n := by
  let n := ⌊1/r⌋₊
  have h₁ : (n:ℝ)*r ≤ 1 := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have h₂ : 1 < ((n:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  refine ⟨n,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [aperture,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem widths_of_countable (hn : Tendsto N l atTop) (hA : 0 < A) (p : ℕ) :
    ∃ B > (0:ℝ), ∀ X, (∀ n, Price l N (aperture n) p A X) → Widths l N p B X := by
  obtain ⟨B,hB,hh⟩ := enlargement hn hA zero_lt_two p
  refine ⟨B,hB,fun X hx r hr hu => ?_⟩
  obtain ⟨n,h₁,h₂⟩ := aperture_cover hr hu
  exact hh _ (aperture_pos n) r ⟨h₁,h₂⟩ X (hx n)

theorem choose_slow (hn : Tendsto N l atTop) {P : ℕ → ι → Prop}
    (h : ∀ n, ∀ᶠ i in l, P n i) :
    ∃ m : ι → ℕ, Tendsto m l atTop ∧ ∀ᶠ i in l, P (m i) i := by
  let m (i : ι) := Nat.findGreatest (fun k => P k i) (N i)
  refine ⟨m,tendsto_atTop.mpr fun n => ?_,?_⟩
  · filter_upwards [hn.eventually_ge_atTop n,h n] with i hi hj
    exact Nat.le_findGreatest (P := fun k => P k i) hi hj
  filter_upwards [h 0] with i hi
  exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le _) hi

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
