module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Band.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Truncate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pinning all distant unobserved cells changes a free increment
by the logarithm of a density ratio. The capped logarithm has the
same exponential bound as the conditional comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat Exterior)
open Angle.Chart (conditional)
open Reflect.Trial (posterior_stays)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Reflect.Trial (increment increment_mixed increment_notMem loss_zero loss_test loss_nonneg)
open Angle (TruncatesAt)

variable {E : ℝ}

theorem PinAt.truncates (hc : PinAt P μ t n E) (h : Reported ν p P κ δ)
    (hs : Stationary P μ) (hE : 0 ≤ E) (ht : 1 ≤ t) : TruncatesAt P μ t n (2*E) := by
  intro i hi T hT
  by_cases hi' : i ∈ T
  · let W := Trace.window t i
    let J := T \ W
    have hw : i ∈ W := Trace.window_self _ _
    have hj : ∀ u ∈ J, 1 < ‖u-i‖ := by
      intro u hu
      have h₁ : (t:ℝ) < ‖u-i‖ := lt_of_not_ge fun h =>
        (Finset.mem_sdiff.mp hu).2 (Draw.window_eq.mpr h)
      exact lt_of_le_of_lt (by exact_mod_cast ht) h₁
    have he : T \ J = T ∩ W := by
      ext a
      simp only [J,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    let F (q : Word A R × Ω) := Reflect.Trial.loss (mixedFree P q.1 T {i} J q.2)
    have hm : Stress.Fixed.Gap.Report.Test F 1 := loss_test
      (measurable_from_prod_countable_right fun y => measurable_mixedFree P y T {i} J)
    obtain ⟨Z,⟨_,hZ⟩,hz,hpair⟩ := hc i hi T hT hi'
    change (∫ q, Reflect.Trial.loss (increment P (Carrier.extend q.1) T i q.2 -
      increment P (Carrier.extend q.1) (T ∩ W) i q.2) ∂μ) ≤ _
    simp_rw [increment_mixed P hT i W hw]
    change (∫ q, F q ∂μ) ≤ _
    rw [← hs (T \ J) (Finset.sdiff_subset.trans hT) hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz zero_le_two)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun q => integral_nonneg fun _ => loss_nonneg _)
      ((hZ.integrable μ).const_mul 2) (.of_forall fun q => ?_)
    have hp := ratio_deviation (y := q.1) h.positive h.floor hi' hj q.2
      (z := Z q) (by rw [he]; exact hpair q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp zero_le_two)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _)
      (((Reflect.Trial.integrable_observable
        (ratio_bounded h.positive h.floor q.1 T J i) _).sub (integrable_const 1)).abs.const_mul 2)
      (.of_forall fun τ => ?_)
    change min 1 |mixedFree P q.1 T {i} J τ| ≤ 2*|Carrier.ratio P q.1 T J i τ - 1|
    rw [mixedFree_single,abs_neg]
    exact Carrier.log_near (ratio_pos ..)
  have hn : i ∉ T ∩ StatisticalMechanics.move i (box t) := fun hg => hi' (Finset.mem_inter.mp hg).1
  simp only [increment_notMem P _ hi',increment_notMem P _ hn,sub_self,loss_zero,integral_zero]
  exact mul_nonneg zero_le_two hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
