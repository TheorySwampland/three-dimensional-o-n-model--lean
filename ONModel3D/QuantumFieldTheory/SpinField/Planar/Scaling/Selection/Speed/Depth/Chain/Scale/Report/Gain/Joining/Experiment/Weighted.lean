module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Test

/-! A bounded observation may be retained under the same convergence that transfers each price. No independence between the observation and the letters is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Separation.Transfer (Vanishes)
open scoped Classical Topology

namespace Reading

local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {X : Type} [MeasurableSpace X] {I B : Type} [Fintype I] [Fintype B]
    {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : ProbabilityMeasure Y} {ν : ProbabilityMeasure Z}
    {ρ : ProbabilityMeasure X} {π : ℕ → X → Y} {G : X → Z}

theorem price_test {P : Y → Law B} (h : ∀ b, Measurable fun y => (P y).mass b)
    {w : B → ℝ} (hw : ∀ b, w b ∈ Set.Icc (0:ℝ) 2) :
    Check (fun y => (P y).mean w / 2) 1 := by
  refine ⟨(measurable_fun_sum _ fun b _ => (h b).mul measurable_const).div_const _,fun y => ?_⟩
  rw [abs_of_nonneg (div_nonneg ((P y).mean_nonneg fun b => (hw b).1) zero_le_two)]
  exact div_le_one_of_le₀ ((P y).mean_le fun b => (hw b).2) zero_le_two

theorem price_error {P R : ℕ → X → Law B}
    (h : ∀ b, Vanishes ρ.toMeasure (fun n x => (P n x).mass b - (R n x).mass b))
    (w : B → ℝ) :
    Vanishes ρ.toMeasure (fun n x => (P n x).mean w / 2 - (R n x).mean w / 2) := by
  have hs (S : Finset B) : Vanishes ρ.toMeasure
      (fun n x => ∑ b ∈ S, ((P n x).mass b - (R n x).mass b) * w b / 2) := by
    induction S using Finset.induction_on with
    | empty => simp [Recovery.Separation.Transfer.Vanishes]
    | @insert b S hb ih =>
      simp only [sum_insert hb]
      refine Vanishes.add ?_ ih
      refine ⟨fun n => (((h b).1 n).mul_const _).div_const _,?_⟩
      simp only [abs_div,abs_mul,integral_div,integral_mul_const]
      simpa only [zero_mul,zero_div] using ((h b).2.mul_const |w b|).div_const |(2:ℝ)|
  simpa only [Law.mean,sub_mul,← sum_div,sum_sub_distrib,sub_div] using hs univ

theorem retained_product {f : I → ℕ → Y → ℝ} {g : I → Z → ℝ}
    {u : ℕ → Y → ℝ} {v : Z → ℝ}
    (hπ : ∀ n, MeasurePreserving (π n) ρ.toMeasure μ.toMeasure)
    (hG : MeasurePreserving G ρ.toMeasure ν.toMeasure)
    (hu : ∀ n, Check (u n) 1) (hv : Check v 1)
    (he : Vanishes ρ.toMeasure (fun n x => u n (π n x) - v (G x)))
    (hf : ∀ i n, Check (f i n) 1) (hg : ∀ i, Check (g i) 1)
    (hc : ∀ i, Vanishes ρ.toMeasure (fun n x => f i n (π n x) - g i (G x))) :
    Tendsto (fun n => ∫ y, u n y * ∏ i, f i n y ∂μ.toMeasure) atTop
      (𝓝 (∫ z, v z * ∏ i, g i z ∂ν.toMeasure)) := by
  let F : Option I → ℕ → Y → ℝ := fun i => i.elim u f
  let H : Option I → Z → ℝ := fun i => i.elim v g
  have h := product (f := F) (g := H) hπ hG
    (by rintro (_|i); exact hu; exact hf i)
    (by rintro (_|i); exact hv; exact hg i)
    (by rintro (_|i); exact he; exact hc i)
  simpa only [Fintype.prod_option,F,H,Option.elim] using h

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
