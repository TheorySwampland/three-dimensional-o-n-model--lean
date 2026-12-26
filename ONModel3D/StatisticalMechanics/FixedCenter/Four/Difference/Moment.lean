module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Definition

/-! Transport the joint exponential estimate to the snapshot by the
exact change of variables. Erasing the two original angles preserves
the strengths and all radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open MeasureTheory Four.Stream PhaseDiagram
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  (G : Graph N V E) {s y : ℝ}

theorem joint_one (hs : 0 < s) :
    (∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2)
      ∂(Stream.radial N V E).prod (XY.product (Table V E))) = 1 := by
  have h := View.integral G hs (fun _ _ => 1) measurable_const
  simpa only [lintegral_const, measure_univ, mul_one, one_mul] using h.symm

variable [DecidableEq V] [DecidableEq E] {l : Profile N V E → Side E → ℝ}

theorem clear_test (s y : ℝ) (k : Bool) (l : Profile N V E → Side E → ℝ)
    (p : Profile N V E) (θ : Table V E → Circle) :
    Scale.test G s y k l (View.clear G p) θ =
      Scale.test G s y k (l ∘ View.clear G) p θ := by
  rw [Scale.test, Scale.test, amp_clear]
  rfl

theorem moment (hs : 0 < s) (hy : 0 < y) (hy' : y < 1/4) (k : Bool)
    (hl : Measurable l) (hb : ∀ p, Positive p → ∀ i, |l p i| ≤ 1) :
    Moment (G.snap s)
      (fun ω => (y * reading G s k l ω - Shift.expense s y (G.T ω.1 s ω.2 true))/3) 0 := by
  let F (p : Profile N V E) (θ : Table V E → Circle) :=
    ENNReal.ofReal (Real.exp (Scale.test G s y k l p θ))
  have hm := Scale.measurable_test G s y k hl
  have hf : Measurable (Function.uncurry F) := hm.exp.ennreal_ofReal
  have he := View.integral G hs F hf
  simp only [F, clear_test] at he
  have h1 := Scale.integral_probe G hs hy hy' k (hl.comp (View.continuous_clear G).measurable)
    (fun p hp => hb _ hp)
  refine ⟨(hm.comp ((View.continuous_record G s).measurable.prodMk
    (View.measurable_phase G s))).aemeasurable,?_⟩
  rw [Real.exp_zero, ENNReal.ofReal_one]
  exact he.trans_le (h1.trans_eq (joint_one G hs))

theorem measurable_signal (s : ℝ) (k : Bool) (i : Side E) :
    Measurable (fun ω => signal G s k ω i) := by
  have hr := (View.continuous_record G s).measurable
  exact Shift.measurable_signal G.u G.v k i ((View.continuous_α G true).measurable.comp hr)
    measurable_const (continuous_radius.measurable.comp hr)
    (Measurable.of_eval fun a => (measurable_pi_apply (true,a)).comp (View.measurable_phase G s))

theorem measurable_reading (s : ℝ) (k : Bool) (hl : Measurable l) :
    Measurable (reading G s k l) :=
  Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp
    (hl.comp (View.continuous_record G s).measurable)).mul (measurable_signal G s k i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
