module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Maximum
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Moment
import Mathlib.Tactic

/-! Moment and maximum bounds under a base probability law independent of
the mesh increments. The coefficients may depend on the base variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

open Five.Change (Moment)
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem product_moment {F : Ω × Sample m ι → ℝ} (hm : Measurable F)
    (hf : ∀ z, Integrable (fun W => Real.exp (F (z,W))) (law m ι Δ) ∧
      (∫ W, Real.exp (F (z,W)) ∂law m ι Δ) ≤ 1) :
    Moment (μ.prod (law m ι Δ)) F 0 := by
  refine ⟨hm.aemeasurable, ?_⟩
  rw [lintegral_prod _ hm.exp.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp 0)) fun z => ?_).trans_eq
    (by simp)
  exact (Moment.of_integral (F := fun W => F (z,W)) (hf z).1
    (by rw [Real.exp_zero]; exact (hf z).2)).bound

theorem product_maximum [DecidableEq ι] (m : ℕ) (i : ι) (hΔ : 0 < Δ) (hb : 0 < b)
    (hm : (m:ℝ)*Δ ≤ b) (hr : 0 < r) :
    (μ.prod (law m ι Δ)).real {z | r ≤ maximum z.2 i} ≤ 2 * Real.exp (-(r^2/(2*b))) := by
  have he : {z : Ω × Sample m ι | r ≤ maximum z.2 i} =
      Set.univ ×ˢ {W | r ≤ maximum W i} := by ext; simp
  rw [he,measureReal_def,Measure.prod_prod,measure_univ,one_mul]
  exact maximum_le m i hΔ hb hm hr

variable {a : Fin m → Ω → State ι → State ι}

omit [Fintype ι] in
theorem measurable_parameter (ha : ∀ j, Measurable (Function.uncurry (a j))) (z : Ω) (j : Fin m) :
    Measurable (a j z) :=
  (ha j).comp (measurable_const.prodMk measurable_id)

theorem measurable_score (ha : ∀ j, Measurable (Function.uncurry (a j)))
    (j : Fin m) (k : ℕ) {q : Sample m ι → State ι} (hq : Measurable q) :
    Measurable fun z : Ω × Sample m ι => score Δ (a j z.1 (X z.2 k)) (q z.2) := by
  have hm : Measurable (fun z : Ω × Sample m ι => a j z.1 (X z.2 k)) :=
    (ha j).comp (measurable_fst.prodMk ((continuous_X k).measurable.comp measurable_snd))
  unfold score
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hi := (measurable_pi_apply i).comp hm
  exact (hi.mul ((measurable_pi_apply i).comp (hq.comp measurable_snd))).sub
    ((hi.pow_const 2).const_mul _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
