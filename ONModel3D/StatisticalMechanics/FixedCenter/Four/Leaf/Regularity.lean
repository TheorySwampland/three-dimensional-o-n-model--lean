module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Result

/-! The derivatives used in the pointwise equations are continuous in
time and the radii on the open positive orthant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

omit [DecidableEq V] [DecidableEq E] in
theorem continuousOn_density (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) :
    ContinuousOn (fun p => density u v α t p.1 p.2) (region E) :=
  fun _ hp => ((regular_point ha t hp).density_cont u v).continuousWithinAt

theorem continuousOn_first_density (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (i : Side E) :
    ContinuousOn (fun p => partialD (density u v α t p.1) p.2 i) (region E) := by
  have h : ContinuousOn (fun p => spaceRate u v α t p.1 p.2 i) (region E) :=
    fun _ hp => ((regular_point ha t hp).spaceRate_cont u v i).continuousWithinAt
  exact ((continuousOn_density u v ha t).mul h).congr fun _ hp =>
    (partial_density u v ha t hp.1 hp.2 i).eq

theorem continuousOn_timeRate (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (i : Side E) :
    ContinuousOn (fun p => timeRate u v α t p.1 p.2 i) (region E) := by
  intro p hp
  have hc := (regular_point ha t hp).C_cont u v i
  have hr : ContinuousAt (fun p : ℝ × (Side E → ℝ) => p.2 i) p :=
    (continuous_apply i).continuousAt.comp continuous_snd.continuousAt
  have hs : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  exact (((continuousAt_const.div continuous_fst.continuousAt hs.ne').add
    (((hr.pow 2).add continuousAt_const).div
      (continuousAt_const.mul (continuous_fst.continuousAt.pow 2))
      (mul_pos zero_lt_two (sq_pos_of_pos hs)).ne')).sub continuousAt_const).sub
        (hc.div continuous_fst.continuousAt hs.ne')

theorem continuousOn_time_density (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) :
    ContinuousOn (fun p => deriv (fun y => density u v α t y p.2) p.1) (region E) := by
  have hh : ContinuousOn (fun p => ∑ i, timeRate u v α t p.1 p.2 i) (region E) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_timeRate u v ha t i
  exact ((continuousOn_density u v ha t).mul hh).congr fun _ hp =>
    (time_density u v ha t hp.1 hp.2).deriv

theorem continuousOn_time_gain (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) :
    ContinuousOn (fun p => deriv (fun y => gain u v α t y p.2) p.1) (region E) := by
  have hh : ContinuousOn (fun p => ∑ i, central u v α t p.1 p.2 i) (region E) :=
    continuousOn_finsetSum _ fun i _ _ hp =>
      ((regular_point ha t hp).central_cont u v i).continuousWithinAt
  exact (hh.neg.div continuous_fst.continuousOn (fun p hp => (show 0 < p.1 from hp.1).ne')).congr
    fun _ hp => (time_gain u v ha t hp.1 hp.2).deriv

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
