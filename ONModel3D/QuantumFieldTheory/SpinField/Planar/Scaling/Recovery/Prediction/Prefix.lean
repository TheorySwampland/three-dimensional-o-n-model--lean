module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Limit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Read a single magnetic test from a finite prefix of the record.
The cost is bounded so this step requires no moment of the limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction

open Critical Filter MeasureTheory Cell Scaling
open scoped Topology

def cost (x y : ℝ) := min 1 |x-y|

theorem cost_nonneg (x y : ℝ) : 0 ≤ cost x y :=
  le_min zero_le_one (abs_nonneg _)

theorem cost_le (x y : ℝ) : cost x y ≤ 1 := min_le_left ..

theorem cost_step (x y z : ℝ) : cost x z ≤ |x-y| + cost y z := by
  rcases le_total (1 : ℝ) |y-z| with h | h
  · rw [show cost y z = 1 from min_eq_left h]
    exact (cost_le x z).trans (le_add_of_nonneg_left (abs_nonneg _))
  rw [show cost y z = |y-z| from min_eq_right h]
  exact (min_le_right _ _).trans (abs_sub_le x y z)

private theorem cost_next (x y z : ℝ) : cost x z ≤ cost x y + |y-z| := by
  simpa only [cost,abs_sub_comm z x,abs_sub_comm z y,abs_sub_comm y x,add_comm] using
    cost_step z y x

variable {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}

theorem integrable_cost (M : Measure Ω) [IsFiniteMeasure M]
    (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => cost (f x) (g x)) M :=
  Integrable.of_bound (measurable_const.min ((hf.sub hg).norm)).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_of_nonneg (cost_nonneg _ _)).trans_le (cost_le ..))

private theorem bounded_approx (M : Measure Ω) [IsProbabilityMeasure M]
    (hf : Measurable f) {d : ℝ} (hd : 0 < d) :
    ∃ g : Ω → ℝ, Measurable g ∧ Integrable g M ∧ (∫ x, cost (f x) (g x) ∂M) < d := by
  let g (n : ℕ) (x : Ω) := if |f x| ≤ (n:ℝ) then f x else 0
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const
  have e : Tendsto (fun n => ∫ x, cost (f x) (g n x) ∂M) atTop (𝓝 0) := by
    rw [← integral_zero (μ := M) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (integrable_cost M hf (hg n)).aestronglyMeasurable) (integrable_const _)
      (fun _ => .of_forall fun _ => (Real.norm_of_nonneg (cost_nonneg _ _)).trans_le
        (cost_le ..)) (.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f x|] with n hn
    simp [g,hn,cost]
  obtain ⟨n,hn⟩ := (e.eventually_lt_const hd).exists
  refine ⟨g n,hg n,Integrable.of_bound (hg n).aestronglyMeasurable (n:ℝ)
    (.of_forall fun x => ?_),hn⟩
  simp only [Real.norm_eq_abs,g]
  split
  · assumption
  simp

private def inflate (j : ℕ) (r : Row j) (i : ℕ) : Bool :=
  if h : i < j then r ⟨i,h⟩ else false

private theorem inflate_limit (x : ℕ → Bool) :
    Tendsto (fun j => inflate j (fun i => x i.val)) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with j hj
  simp [inflate,hj]

theorem on_bits (M : Measure (ℕ → Bool)) [IsProbabilityMeasure M]
    {f : (ℕ → Bool) → ℝ} (hf : Measurable f) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∃ g : Row j → ℝ,
      (∫ x, cost (f x) (g (fun i => x i.val)) ∂M) < d := by
  have he := half_pos hd
  obtain ⟨u,hum,hu,hc⟩ := bounded_approx M hf he
  obtain ⟨v,hv,hvi⟩ := hu.exists_boundedContinuous_integral_sub_le he
  have hm := v.continuous.measurable
  have hv' : (∫ x, cost (f x) (v x) ∂M) < d := by
    have hi := integrable_cost M hf hum
    refine (integral_mono (integrable_cost M hf hm) (hi.fun_add (hu.sub hvi).norm)
      (fun x => ?_)).trans_lt ?_
    · simpa only [Real.norm_eq_abs,Pi.sub_apply] using cost_next (f x) (u x) (v x)
    rw [integral_add hi (hu.sub hvi).norm]
    exact (add_lt_add_of_lt_of_le hc hv).trans_eq (add_halves d)
  let A (j : ℕ) (x : ℕ → Bool) := inflate j (fun i => x i.val)
  have hA (j : ℕ) : Measurable (A j) := (measurable_of_finite (inflate j)).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.val)
  have h : Tendsto (fun j => ∫ x, cost (f x) (v (A j x)) ∂M) atTop
      (𝓝 (∫ x, cost (f x) (v x) ∂M)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (integrable_cost M hf (hm.comp (hA j))).aestronglyMeasurable)
      (integrable_const _) (fun _ => .of_forall fun _ =>
        (Real.norm_of_nonneg (cost_nonneg _ _)).trans_le (cost_le ..)) (.of_forall fun x => ?_)
    exact tendsto_const_nhds.min
      (tendsto_const_nhds.sub (v.continuous.continuousAt.tendsto.comp (inflate_limit x))).abs
  filter_upwards [h.eventually_lt_const hv'] with j hj
  exact ⟨v ∘ inflate j,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction
end
