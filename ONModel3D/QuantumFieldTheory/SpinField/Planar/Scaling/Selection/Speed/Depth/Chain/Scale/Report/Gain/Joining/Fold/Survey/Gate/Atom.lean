module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Observe

/-! Only the probability of the bounded endpoint test is divided by the atom floor. Neither alarm uses this division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded Reads alarm bounded_alarm)
open Sweep (Census Rate Runs kept kept_bounded)
open Precision.Forest (value)
open Precision.Portion (UnitTest ratio excess Moment Inward)
open scoped Classical ProbabilityTheory

variable {W I : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {w : Weight Λ W}

variable {D F : Evidence W} {X Y Z : (Pattern 2 Λ × W) → ℝ} {ε κ η δ α β : ℝ}

variable [IsProbabilityMeasure w.law]

def Floor (w : Weight Λ W) (F : Evidence W) (κ : ℝ) :=
  ∀ x, κ ≤ w.law.real {y | F.same x y}

theorem atom (h : Floor w F κ) (hk : 0 < κ) (hx : Bounded X)
    (hp : (∫ y, X y ∂w.law) ≤ κ * δ) (x : Pattern 2 Λ × W) :
    (∫ y, X y ∂w.posterior F x) ≤ δ := by
  let u := fun z => ∫ y, X y ∂w.posterior F z
  let C := {y | F.same x y}
  have hu := hx.average (w.posterior F)
  have hm : MeasurableSet C := by
    have hs : MeasurableSet {y : Pattern 2 Λ × W | F.code x.2 y.2} :=
      measurable_snd (Set.toFinite {y : W | F.code x.2 y}).measurableSet
    have he : C = (⋂ i : ↥Λ, ⋂ _ : i.val ∈ F.pins, {y | x.1 i = y.1 i}) ∩
        {y | F.code x.2 y.2} := by
      ext y
      simp only [C,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
      exact ⟨fun z => ⟨z.raw,z.atom⟩,fun z => ⟨z.1,z.2⟩⟩
    rw [he]
    exact MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun measurable_const ((measurable_pi_apply i).comp measurable_fst)) hs
  apply le_of_mul_le_mul_left _ hk
  refine le_trans (mul_le_mul_of_nonneg_right (h x) (hu.lower x)) ?_
  have hc : C.indicator (fun _ => u x) ≤ u := by
    intro y
    by_cases hy : y ∈ C
    · rw [Set.indicator_of_mem hy]
      exact (average_recorded w F X _ _ hy).le
    rw [Set.indicator_of_notMem hy]
    exact hu.lower y
  have ht := integral_mono ((integrable_const (u x)).indicator hm) (hu.integrable w.law) hc
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,hx.invariant _ (w.stationary F)] at ht
  exact ht.trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
