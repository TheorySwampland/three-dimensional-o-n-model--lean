module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Observe

/-! Order the shells from the outside in. Data carried to the next posterior include each previous test, its first alarm and its comparison with the other trial. -/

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

variable {E : I → Evidence W} {P B H : I → (Pattern 2 Λ × W) → ℝ} {level : I → ℕ}
    [IsProbabilityMeasure w.law]

theorem inward (hP : ∀ i, UnitTest (P i)) (hH : ∀ i, UnitTest (H i))
    (hk : 0 < κ) (hl : ∀ i x, κ ≤ H i x)
    (hq : ∀ i, Recorded (E i) (H i))
    (hr : ∀ i j, i ≠ j → level j ≤ level i → Recorded (E i) (P j) ∧ Recorded (E i) (H j))
    (he : ∀ i x, (∫ y, P i y ∂w.posterior (E i) x) ≤ H i x) :
    Inward w.law (ratio P H) level := by
  intro i S hi hs
  have hz : Recorded (E i) (∏ j ∈ S, ratio P H j) := by
    intro x y hxy
    rw [Finset.prod_apply,Finset.prod_apply]
    apply prod_congr rfl
    intro j hj
    obtain ⟨hp,hh⟩ := hr i j (ne_of_mem_of_not_mem hj hi).symm (hs _ hj)
    rw [ratio,ratio,hp x y hxy,hh x y hxy]
  have hn (x : (Pattern 2 Λ × W)) : 0 ≤ (∏ j ∈ S, ratio P H j) x := by
    rw [Finset.prod_apply]
    exact prod_nonneg fun j _ => div_nonneg ((hP j).nonneg x) ((hH j).nonneg x)
  have hu (T : Finset I) := Precision.Portion.ratio_integrable (μ := w.law) hP hH hk hl T
  have hv := hu (insert i S)
  rw [prod_insert hi] at hv
  exact turn hz (hq i) (hP i).nonneg (fun x => hk.trans_le (hl i x)) hn hv (hu S) (he i)

theorem probability (hp : ∀ i, Bounded (P i)) (hb : ∀ i, Bounded (B i))
    (hh : ∀ i, Bounded (H i)) (hk : 0 < κ) (hl : ∀ i x, κ ≤ H i x)
    (hq : ∀ i, Recorded (E i) (H i))
    (hr : ∀ i j, i ≠ j → level j ≤ level i →
      Recorded (E i) (P j) ∧ Recorded (E i) (B j) ∧ Recorded (E i) (H j))
    (he : ∀ i x, (∫ y, kept (P i) (B i) y ∂w.posterior (E i) x) ≤ H i x)
    (ha : 0 < α) (hc : 0 < β) (hm : Moment w.law B (α^2)) (ht : Moment w.law H (β^4)) :
    Moment w.law P (α + β) := by
  have ht₀ {f : (Pattern 2 Λ × W) → ℝ} (hf : Bounded f) : UnitTest f := ⟨hf.measurable,hf.lower,hf.upper⟩
  have hp' (i) := ht₀ (hp i)
  have hb' (i) := ht₀ (hb i)
  have hh' (i) := ht₀ (hh i)
  have hx := Precision.Portion.excess_test hp' hb'
  refine Precision.Portion.mismatch hp' hb' hh' hk hl ha hc
    (inward (level := level) hx hh' hk hl hq ?_ ?_) hm ht
  · intro i j hij hj
    obtain ⟨h₁,h₂,h₃⟩ := hr i j hij hj
    refine ⟨fun x y hv => ?_,h₃⟩
    rw [excess,excess,h₁ x y hv,h₂ x y hv]
  intro i x
  have h := kept_bounded (hp i) (hb i)
  refine le_trans ?_ (he i x)
  refine integral_mono (hx i).integrable (h.integrable _) fun y =>
    max_le ?_ (h.lower y)
  rw [kept,mul_sub,mul_one]
  exact sub_le_sub_left (mul_le_of_le_one_left ((hb i).lower y) ((hp i).upper y)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
