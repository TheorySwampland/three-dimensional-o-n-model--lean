module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Bound

/-! Substitution in finite products for varying measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

variable {Ω ι α : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω}
    {X Y : ι → Ω → ℝ}

theorem Vanishes.zero (hm : ∀ i, IsFiniteMeasure (μ i)) :
    Vanishes l μ (fun _ => 0) := by
  refine ⟨fun i => ?_, fun n hn => ?_⟩
  · let _ := hm i
    exact ⟨measurable_const, fun n => by
      simpa only [Pi.zero_apply] using (integrable_const ((0:ℝ)^(2*n)) : Integrable _ (μ i))⟩
  · have hne : 2*n ≠ 0 := by omega
    simpa only [energy,Pi.zero_apply,zero_pow hne,integral_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := l))

theorem Bounded.finset_prod (hm : ∀ i, IsFiniteMeasure (μ i))
    (hb : ∃ C : ℝ, ∀ᶠ i in l, (μ i Set.univ).toReal ≤ C)
    (s : Finset α) {F : α → ι → Ω → ℝ}
    (hF : ∀ a ∈ s, Bounded l μ (F a)) :
    Bounded l μ (fun i => ∏ a ∈ s, F a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Bounded.one (l := l) hm hb
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

theorem Vanishes.finset_prod_sub (hm : ∀ i, IsFiniteMeasure (μ i))
    (hb : ∃ C : ℝ, ∀ᶠ i in l, (μ i Set.univ).toReal ≤ C)
    (s : Finset α) {F G : α → ι → Ω → ℝ}
    (hF : ∀ a ∈ s, Bounded l μ (F a))
    (hFG : ∀ a ∈ s, Vanishes l μ (fun i => F a i - G a i)) :
    Vanishes l μ (fun i => (∏ a ∈ s, F a i) - (∏ a ∈ s, G a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,sub_self] using Vanishes.zero (l := l) hm
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hd := hFG a (Finset.mem_insert_self a s)
    have hGa : Bounded l μ (G a) := by
      convert hFa.add (hd.neg.bounded hb) using 1
      funext i
      abel
    have hp := Bounded.finset_prod hm hb s (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    have he := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
      (fun b hb => hFG b (Finset.mem_insert_of_mem hb))
    have hg := he.mul_bounded hGa
    convert (hd.mul_bounded hp).add hg using 1
    funext i σ
    simp only [Finset.prod_insert ha,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Finset.prod_apply]
    ring

theorem Vanishes.integral (hx : Vanishes l μ X)
    (hm : ∀ i, IsFiniteMeasure (μ i))
    (hb : ∃ C : ℝ, ∀ᶠ i in l, (μ i Set.univ).toReal ≤ C) :
    Tendsto (fun i => ∫ σ, X i σ ∂μ i) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (hx.limit 1 (by omega))
  have ht' := ht.mul (tendsto_const_nhds (x := Real.sqrt C))
  refine squeeze_zero_norm' ?_ (by
    simpa only [Function.comp_apply,Real.sqrt_zero,zero_mul] using ht')
  filter_upwards [hC] with i hi
  let _ := hm i
  have hle := OrderedPhase.Wick.abs_integral_mul_le_sqrt ((hx.all i).squared 1)
    (show Integrable (fun _ : Ω => (1:ℝ)^2) (μ i) from integrable_const _)
  rw [Real.norm_eq_abs]
  refine (show |∫ σ, X i σ ∂μ i| ≤
      Real.sqrt (energy (μ i) (X i) 1) * Real.sqrt ((μ i Set.univ).toReal) from
    by simpa [energy,measureReal_def] using hle).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
