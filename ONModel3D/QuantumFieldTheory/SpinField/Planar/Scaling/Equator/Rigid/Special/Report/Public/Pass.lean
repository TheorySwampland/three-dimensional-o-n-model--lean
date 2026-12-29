module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrate the two-root limit only after the common-sample
limit is known at each fixed pair of public parameters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public

open MeasureTheory Filter
open scoped Topology

variable {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : ℕ → A → Ω → ℝ} {C D : ℝ}

theorem pass (P : Measure A) [IsProbabilityMeasure P]
    (hf : ∀ n, Measurable (fun z : A × Ω => F n z.1 z.2))
    (hg : ∀ n, Measurable (fun z : A × Ω => G n z.1 z.2))
    (hF : ∀ᶠ n in atTop, ∀ a, MemLp (F n a) 2 μ ∧ lpNorm (F n a) 2 μ ≤ C)
    (hG : ∀ᶠ n in atTop, ∀ a, MemLp (G n a) 2 μ ∧ lpNorm (G n a) 2 μ ≤ D)
    {K : A → A → ℝ}
    (hk : ∀ a b, Tendsto (fun n => ∫ ω, F n a ω * G n b ω ∂μ) atTop (𝓝 (K a b))) :
    Tendsto (fun n => ∫ ω, (∫ a, F n a ω ∂P) * (∫ b, G n b ω ∂P) ∂μ)
      atTop (𝓝 (∫ a, ∫ b, K a b ∂P ∂P)) := by
  let H (n : ℕ) (a b : A) := ∫ ω, F n a ω * G n b ω ∂μ
  have hm (n) : StronglyMeasurable (Function.uncurry (H n)) := by
    let f (z : (A × A) × Ω) := F n z.1.1 z.2 * G n z.1.2 z.2
    have he : Measurable f :=
      ((hf n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hg n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact he.stronglyMeasurable.integral_prod_right'

  have hb : ∀ᶠ n in atTop, ∀ a b, ‖H n a b‖ ≤ C * D := by
    filter_upwards [hF,hG] with n h₁ h₂
    exact fun a b => (norm_integral_le_integral_norm _).trans
      (product_bound (h₁ a) (h₂ b))
  have ht (a : A) : Tendsto (fun n => ∫ b, H n a b ∂P) atTop (𝓝 (∫ b, K a b ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C*D) ?_ ?_
      (integrable_const _) (Eventually.of_forall (hk a))
    · exact Eventually.of_forall fun n => ((hm n).comp_measurable
        (measurable_const.prodMk (measurable_id (α := A)))).aestronglyMeasurable
    exact hb.mono fun n hn => Eventually.of_forall (hn a)
  suffices hh : Tendsto (fun n => ∫ a, ∫ b, H n a b ∂P ∂P) atTop
      (𝓝 (∫ a, ∫ b, K a b ∂P ∂P)) by
    refine hh.congr' ?_
    filter_upwards [hF,hG] with n h₁ h₂
    exact (average P (hf n) (hg n) h₁ h₂).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C*D)
    (Eventually.of_forall fun n => (hm n).integral_prod_right.aestronglyMeasurable)
    ?_ (integrable_const _) (Eventually.of_forall ht)
  filter_upwards [hb] with n hn
  refine Eventually.of_forall fun a => ?_
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall (hn a))).trans_eq
    (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public
