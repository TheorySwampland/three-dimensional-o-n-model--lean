module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restart

/-! A true restarted price survives the deletion of every generation
above the observation. This uses the original price normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}



open StatisticalMechanics NonGaussian Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt)
open Frontier.Letter.Physical (row_eq feed_succ)
open Raw.Exchange (Carries original_carries tilt_carries)
open scoped ENNReal

variable {σ : Sensor L} {Z : Finset Site} {k : ℕ}

namespace Sensor

variable [Nonempty U]

variable [Fintype B] [Fintype U] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (r : Rows L B) (t : Balance.Track B ρ J b G)
    (p : PricesAt B m Z) (hν : IsFreeBoundaryState betaChi ν)


def neutrality (σ : Sensor L) (h : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    {n : ℕ} (hn : k+2 ≤ n) :
    Delete.Neutral (A := L.letter B U) (Λ := L.region) (rangeTo L n) (r.restart t p k hν).weight ν (r.book t)
      (bias σ r t p hν h) := by
  let a := r.restart t p k hν
  have hp : 0 < scale r t p hν k := a.tilt.mean_pos a.base
  refine ⟨?_,r.rows t,?_,carries σ r t p hν h,
    fun x => a.tilt.factor x / scale r t p hν k,?_,a.tilt.measurable.div_const _,
    fun x => div_pos (a.tilt.positive _) hp,⟨a.right / scale r t p hν k,
      fun x => div_le_div_of_nonneg_right (a.tilt.bounds x).2 hp.le⟩,?_⟩
  · intro η i hi x y he
    exact (r.book t).earlier i η x y fun j hj =>
      he j (mem_rangeTo.mpr (le_trans (le_of_lt hj) (mem_rangeTo.mp hi)))
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_map.mp hi
    exact mem_rangeTo.mpr hn
  · intro η x y he
    exact congrArg (· / scale r t p hν k)
      (a.known η x y fun i hi => he i (mem_rangeTo.mpr ((le_of_lt hi).trans hn)))
  intro x
  exact Bias.factors_weight (slot h) (price p b k) hp (price_eq σ p b h) x
    (fun z => (show (0:ℝ) ≤ 1/2 by norm_num).trans (p.bounds z _).1)

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
