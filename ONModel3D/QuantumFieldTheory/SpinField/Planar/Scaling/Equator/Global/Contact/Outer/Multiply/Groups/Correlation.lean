module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Report
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith

/-! Control the true angular correlations using the report with an
empty fixed record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Filter Set
open Plane.Bridge (Config)
open Recovery.Relay.Label (centered centered_ae centered_measurable centered_bound clip clip_nonneg
  clip_le_one clip_eq condExp_unit decode forecast integrable_bound integral_mul_condExp)
open scoped BigOperators

/-- The empty-record report controls correlation against any bounded exterior weight. -/
theorem estimate_correlation {K : Type} [Fintype K] {ν : ProbabilityMeasure Config}
    {D Y : MeasurableSpace Config} {b : Config → K} {η : ℝ}
    (h : Entry.Estimate ν D ⊥ Y b η) (hd : D ≤ MeasurableSpace.pi) (hy : Y ≤ MeasurableSpace.pi) :
    letI : MeasurableSpace Config := MeasurableSpace.pi
    ∀ {N : ℕ} {f : Config → K → Fin (N+1)}, Measurable[D] f →
      (∑ k, ∫ x, |forecast ν.toMeasure D b k x - decode N (f x k)| ∂ν.toMeasure) ≤ η + η →
      ∀ {d w : Config → ℝ}, Measurable[D] d → (∀ x, 0 ≤ d x ∧ d x ≤ 1) →
        Measurable[Y] w → (∀ᵐ x ∂ν.toMeasure, |w x| ≤ 1) →
        |∫ x, (d x - (ν.toMeasure[d | MeasurableSpace.comap f inferInstance]) x) * w x ∂ν.toMeasure|
          ≤ 10*η := by
  intro N f hf hs d w hdm hd₁ hwm hw₁
  classical
  let _ : MeasurableSpace Config := MeasurableSpace.pi
  let C := MeasurableSpace.comap f inferInstance
  let _ : MeasurableSpace Config := MeasurableSpace.pi
  let r := centered ν.toMeasure C d
  let G := ν.toMeasure[r | Y]
  have hC : C ≤ D := hf.comap_le
  have hrI : Integrable r ν.toMeasure := integrable_bound
    ((centered_measurable hC hdm).mono hd le_rfl) (.of_forall (centered_bound hd₁))
  have hG : Measurable[Y] G := stronglyMeasurable_condExp.measurable
  have hGI : Integrable G ν.toMeasure := integrable_condExp
  have hread (s : Set Config) (hsm : MeasurableSet[Y] s) :
      |∫ x, s.indicator r x ∂ν.toMeasure| ≤ 5*η := by
    let g (x : Config) := if x ∈ s then true else false
    let F (j : Bool) : Config → ℝ := if j = true then d else fun _ => 0
    have hg : Measurable[Y] g := Measurable.ite hsm measurable_const measurable_const
    have hF (j : Bool) : Measurable[D] (F j) := by cases j <;> simp [F,hdm]
    have hFb (j : Bool) (x : Config) : 0 ≤ F j x ∧ F j x ≤ 1 := by cases j <;> simp [F,hd₁]
    have hzero : clip 0 = 0 := clip_eq le_rfl zero_le_one
    have he (x : Config) :
        centered ν.toMeasure (C ⊔ ⊥) (F (g x)) x = s.indicator r x := by
      rw [sup_bot_eq]
      by_cases hx : x ∈ s
      · simp [g,F,hx,r]
      · simp [g,F,hx,centered,hzero]
    have hv : |∫ x, centered ν.toMeasure (C ⊔ ⊥) (F (g x)) x ∂ν.toMeasure| ≤ 5*η :=
      h N f hf hs (g := g) (F := F) hg hF hFb
    simpa only [he] using hv
  have hreadG (s : Set Config) (hsm : MeasurableSet[Y] s) :
      |∫ x, s.indicator G x ∂ν.toMeasure| ≤ 5*η := by
    have he : (∫ x, s.indicator G x ∂ν.toMeasure) = ∫ x, s.indicator r x ∂ν.toMeasure := by
      simp only [integral_indicator (hy s hsm)]
      exact setIntegral_condExp hy hrI hsm
    rw [he]
    exact hread s hsm
  let s := G ⁻¹' Ici 0
  have hsm : MeasurableSet[Y] s := hG measurableSet_Ici
  have hsplit (x : Config) : |G x| = s.indicator G x - sᶜ.indicator G x := by
    by_cases hx : x ∈ s
    · have hGx : 0 ≤ G x := hx
      simp [hx,abs_of_nonneg hGx]
    · have hGx : G x ≤ 0 := (lt_of_not_ge (show ¬ 0 ≤ G x from hx)).le
      simp [hx,abs_of_nonpos hGx]
  have hGabs : (∫ x, |G x| ∂ν.toMeasure) ≤ 10*η := by
    simp_rw [hsplit]
    rw [integral_sub (hGI.indicator (hy s hsm)) (hGI.indicator (hy sᶜ hsm.compl))]
    linarith only [(abs_le.mp (hreadG s hsm)).2,(abs_le.mp (hreadG sᶜ hsm.compl)).1]
  have hwM := ((hwm.mono hy le_rfl).aestronglyMeasurable (μ := ν.toMeasure))
  have hwB : ∀ᵐ x ∂ν.toMeasure, ‖w x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hw₁
  have he := centered_ae (μ := ν.toMeasure) (hC.trans hd) (hdm.mono hd le_rfl) hd₁
  have hEq : (∫ x, (d x - (ν.toMeasure[d | C]) x) * w x ∂ν.toMeasure) =
      ∫ x, r x * w x ∂ν.toMeasure :=
    integral_congr_ae ((he.symm).mul (EventuallyEq.rfl : w =ᵐ[ν.toMeasure] w))
  calc
    _ = |∫ x, r x * w x ∂ν.toMeasure| := congrArg abs hEq
    _ = |∫ x, G x * w x ∂ν.toMeasure| :=
      congrArg abs (integral_mul_condExp hy hrI hwm (hrI.mul_bdd hwM hwB))
    _ ≤ ∫ x, |G x * w x| ∂ν.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ x, |G x| ∂ν.toMeasure := by
      refine integral_mono_ae (hGI.mul_bdd hwM hwB).abs hGI.abs ?_
      filter_upwards [hw₁] with x hx
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hx
    _ ≤ 10*η := hGabs

/-- Conditional expectation on a label has a representative bounded at every label. -/
theorem condExp_code {ν : ProbabilityMeasure Config} {I : Type*} [MeasurableSpace I]
    {f : Config → I} (hf : Measurable f) {d : Config → ℝ} (hd : Measurable d)
    (h₁ : ∀ x, 0 ≤ d x ∧ d x ≤ 1) :
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
      ν.toMeasure[d | MeasurableSpace.comap f inferInstance] =ᵐ[ν.toMeasure] c ∘ f := by
  obtain ⟨g,_,hg⟩ := (stronglyMeasurable_condExp (μ := ν.toMeasure)
    (m := MeasurableSpace.comap f inferInstance) (f := d)).exists_eq_measurable_comp
  refine ⟨clip ∘ g,fun i => ⟨clip_nonneg _,clip_le_one _⟩,?_⟩
  filter_upwards [condExp_unit (μ := ν.toMeasure) hf.comap_le hd h₁] with x hx
  change (ν.toMeasure[d | MeasurableSpace.comap f inferInstance]) x = clip (g (f x))
  rw [show g (f x) = (ν.toMeasure[d | MeasurableSpace.comap f inferInstance]) x from (congrFun hg x).symm]
  exact (clip_eq hx.1 hx.2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
