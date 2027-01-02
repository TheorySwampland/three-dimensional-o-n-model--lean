module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Column
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A menu column satisfies every scalar relation between the template
graphs and the private words. Its difference from the corresponding word
sum therefore belongs to the finite span of the template differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Signal Column clip wordGraph)
open Acceleration.Support (Space)
open Recovery.Letter (Word)
open scoped Classical

private theorem tested_span {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (v : ι → E) (x : E)
    (h : ∀ O : E →L[ℝ] ℝ, (∀ a, O (v a) = 0) → O x = 0) :
    ∃ c : ι → ℝ, ∑ a, c a • v a = x := by
  let U := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hU : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mp ((Submodule.Quotient.mk_eq_zero U).mp ?_)
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro f
  refine h (f.comp U.mkQL) fun a => ?_
  rw [ContinuousLinearMap.comp_apply,show U.mkQL (v a) = 0 from
    (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span (Set.mem_range_self a)),map_zero]

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u σ r C T : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} {X : Supply κ Q Δ p d u η}
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val} {m j i b k : ℕ}

set_option maxHeartbeats 900000 in
theorem column_relation (z : Column X s h hw r m j i b k C T)
    (Y : Word A m → Space X.F (r/2) r {0}) (x : low Q Δ p) :
    ∃ c : Fin X.F.ends.count → ℝ, (∑ a, c a •
      (clip (r/2) r (wordGraph h (X.F.ends.inner a) r m j i (s.vector j i b k)) -
        ∑ w, s.weight r m j i b k (X.F.ends.inner a) w • Y w)) =
      z.source x - ∑ w, z.Y.probe w x • Y w := by
  refine tested_span _ _ fun O hO => ?_
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] at hO ⊢
  refine Eq.trans (z.test (fun w => O (Y w)) O (fun a => ?_) x).symm ?_
  · rw [hO a]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  exact sum_congr rfl fun _ _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
