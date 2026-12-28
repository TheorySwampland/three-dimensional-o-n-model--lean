module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Difference

/-! The absolute deviation of a signed average costs at most a
constant times the ordinary average of the single-site deviations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}

def fluctuation (ν : State) (r d : ℕ) (o : Site) (b s : ℕ) (σ : SpinConfiguration 2) :=
  ∫ y, |smooth ν r d o b s (σ,y) - 1| ∂base ν (box r)

theorem fluctuation_nonneg (ν : State) (r d : ℕ) (o : Site) (b s : ℕ) (σ : SpinConfiguration 2) :
    0 ≤ fluctuation ν r d o b s σ := integral_nonneg fun _ => abs_nonneg _

theorem continuous_fluctuation (ν : State) (r d : ℕ) (o : Site) (b s : ℕ) :
    Continuous (fluctuation ν r d o b s) := by
  let f (σ : SpinConfiguration 2) (y : Pattern 2 (box r)) := |smooth ν r d o b s (σ,y) - 1|
  have hc : Continuous f.uncurry := ((continuous_smooth _ _ _ _ _ _).sub continuous_const).abs
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := base ν (box r)) hc isCompact_univ

theorem smooth_at (ν : State) (r d : ℕ) (o : Site) (b s : ℕ) (σ : SpinConfiguration 2) :
    Continuous fun y => smooth ν r d o b s (σ,y) :=
  continuous_curry σ (continuous_smooth _ _ _ _ _ _)

private theorem point_le (hb : 1 ≤ b) (hs : 1 ≤ s) (f : Site → ℝ) :
    |K b s f - 1| ≤ ∑ x ∈ box (b * s), |w b s x| * |f x - 1| := by
  rw [← centered_kernel hb hs, K]
  exact (Finset.abs_sum_le_sum_abs ..).trans_eq (Finset.sum_congr rfl
    (fun _ _ => abs_mul _ _))

theorem integrable_gap (i : Distance) (ν : State) (r d : ℕ) (o : Site) (b s : ℕ)
    (σ : SpinConfiguration 2) :
    Integrable (fun y => ∑ x ∈ box (b * s), |w b s x| *
      i.gap (table ν r d o x (σ,y)) 1) (base ν (box r)) := by
  apply integrable_finsetSum
  intro x _
  have h := i.continuous_gap (continuous_curry σ (continuous_table ν r d o x))
    (continuous_const (y := (1 : ℝ)))
  exact (h.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _

theorem fluctuation_le (hν : IsFreeBoundaryState betaChi ν)
    (r d : ℕ) (o : Site) (hb : 1 ≤ b) (hs : 1 ≤ s) (σ : SpinConfiguration 2) :
    fluctuation ν r d o b s σ ≤
      pointFactor b * variation.block ν r (move o (box d)) o (b * s) σ := by
  refine le_trans ?_ (variation.summed_gap hν (move o (box d)) r b hs o σ)
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (variation.integrable_gap ν r d o b s σ)
    (ae_of_all _ fun y => point_le hb hs (fun x => table ν r d o x (σ,y)))

theorem detail_le (ν : State) (r d : ℕ) (o : Site) (b s t : ℕ) (σ : SpinConfiguration 2) :
    detail ν r d o b s t σ ≤ fluctuation ν r d o b s σ + fluctuation ν r d o b t σ := by
  have hi (k : ℕ) : Integrable (fun y => |smooth ν r d o b k (σ,y) - 1|) (base ν (box r)) :=
    ((smooth_at _ _ _ _ _ _ _).sub continuous_const).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [fluctuation, fluctuation, ← integral_add (hi s) (hi t)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hi s).add (hi t)) (ae_of_all _ fun y => ?_)
  exact (abs_sub_le (smooth ν r d o b s (σ,y)) 1 (smooth ν r d o b t (σ,y))).trans_eq
    (congrArg (_ + ·) (abs_sub_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
