module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Sample
import Mathlib.Analysis.SpecificLimits.Basic

/-! The magnetic projections converge strongly and stay in an
explicit ball about the first admissible index. The representatives
and all finite meshes may vary when the scale changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series

open Real
open Cap.Pass (coefficient)
open Twist.Log (loss)
open Refined.Dyadic (step)

variable {a A b q l s t δ : ℝ} {m n : ℕ}

open Set Filter Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Reservoir (Charts)
open Twist.Subchart (Frame Reads)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B P Q R : VonNeumannAlgebra H} {Ω x y z : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {M : Set ℂ → VonNeumannAlgebra H}
    {κ A₀ : ℝ} {N : ℕ} {E T : Set ℂ} {w : ℕ → H}

namespace Plan

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]
    (d : Plan M Ω B κ t E T m N l A A₀ δ)
    (g : Mesh.Input M Ω) (f : Charts M Ω U K q)
    (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (h : ∀ n ≥ m, Sample u v M κ (step t n) E T P Q R (w n))

include d g f hb hk h

theorem control :
    let X := fun n => K.starProjection (w n)
    Summable (fun n => dist (X n) (X (n+1))) ∧
      ∀ n ≥ m, dist (X m) (X n) ≤ base A δ (step t m) * total q := by
  intro X
  obtain ⟨hs,he⟩ := sum f.lower d.radius d.time d.fit d.amount d.length
  let Y := fun n => X (n+m)
  let b := fun n => Lever.factor δ (step t (m+(n+1))) * Lever.rate A q l (step t (m+(n+1)))
  have hp (n : ℕ) : dist (Y n) (Y (n+1)) ≤ b n := by
    unfold Y X b
    rw [Nat.add_right_comm n 1 m,Nat.add_comm m (n+1),Nat.add_right_comm n 1 m]
    exact d.adjacent g f hb hk (Nat.le_add_left _ _) (h _ (Nat.le_add_left _ _))
      (h _ (Nat.le_succ_of_le (Nat.le_add_left _ _)))
  constructor
  · apply (summable_nat_add_iff m).mp
    refine hs.of_nonneg_of_le (fun _ => dist_nonneg) ?_
    intro i
    have hi := hp i
    unfold Y at hi
    rw [Nat.add_right_comm i 1 m] at hi
    exact hi
  intro n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm m n]
  have ht := (dist_le_range_sum_dist Y n).trans ((Finset.sum_le_sum (fun i _ => hp i)).trans
    ((hs.sum_le_tsum (Finset.range n) (fun i _ => dist_nonneg.trans (hp i))).trans he))
  simpa only [Y,zero_add] using ht

theorem limit :
    ∃ z, z ∈ K ∧ Tendsto (fun n => K.starProjection (w n)) atTop (𝓝 z) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (d.control g f hb hk h).1)
  refine ⟨z,Submodule.starProjection_eq_self_iff.mp ?_,hz⟩
  refine tendsto_nhds_unique_of_eventuallyEq ((K.starProjection.continuous.tendsto _).comp hz) hz ?_
  exact .of_forall fun n => Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem (w n))

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series
end
