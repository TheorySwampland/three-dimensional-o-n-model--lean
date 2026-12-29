module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Prediction.Norm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Projection contracts mean absolute errors, and finite sums add their error bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory

variable {Ω Ξ : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ν : Measure Ω} {ρ : Measure Ξ} {π : Ξ → Ω}

theorem mean_abs_triangle {p q s : Ξ → ℝ}
    (hp : Integrable p ρ) (hq : Integrable q ρ) (hs : Integrable s ρ) :
    (∫ x, |p x - s x| ∂ρ) ≤ (∫ x, |p x - q x| ∂ρ) + ∫ x, |q x - s x| ∂ρ := by
  calc
    _ ≤ ∫ x, |p x - q x| + |q x - s x| ∂ρ :=
      integral_mono (hp.sub hs).abs ((hp.sub hq).abs.add (hq.sub hs).abs)
        fun x => abs_sub_le _ (q x) _
    _ = _ := integral_add' (hp.sub hq).abs (hq.sub hs).abs

theorem projected_mean_error (hπ : MeasurePreserving π ρ ν) {p q : Ω → ℝ}
    (hp : Integrable p ν) (hq : Integrable q ν) {D : MeasurableSpace Ω} :
    (∫ x, |(ν[p | D]) (π x) - (ν[q | D]) (π x)| ∂ρ) ≤
      ∫ x, |p (π x) - q (π x)| ∂ρ := by
  let _ : MeasurableSpace Ω := m
  have hmap {f : Ω → ℝ} (hf : Integrable f ν) :
      (∫ x, f (π x) ∂ρ) = ∫ y, f y ∂ν := by
    rw [← hπ.map_eq] at hf ⊢
    exact (integral_map hπ.measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hce : (fun x => |(ν[p | D]) x - (ν[q | D]) x|) =ᵐ[ν] (fun x => |(ν[p - q | D]) x|) :=
    (condExp_sub hp hq D).symm.fun_comp abs
  calc
    _ = ∫ y, |(ν[p | D]) y - (ν[q | D]) y| ∂ν :=
      hmap (integrable_condExp.sub integrable_condExp).abs
    _ = ∫ y, |(ν[p - q | D]) y| ∂ν := integral_congr_ae hce
    _ ≤ ∫ y, |p y - q y| ∂ν := integral_abs_condExp_le (p - q)
    _ = _ := (hmap (hp.sub hq).abs).symm

theorem projected_sum_error {I : Type*} [Fintype I] (hπ : MeasurePreserving π ρ ν)
    {p : I → Ω → ℝ} {F : I → Ξ → ℝ} (hp : ∀ i, Integrable (p i) ν)
    (hF : ∀ i, Integrable (F i) ρ) {D : MeasurableSpace Ω} :
    (∫ x, |(ν[fun y => ∑ i, p i y | D]) (π x) - ∑ i, F i x| ∂ρ) ≤
      ∑ i, ∫ x, |(ν[p i | D]) (π x) - F i x| ∂ρ := by
  let _ : MeasurableSpace Ω := m
  let e (i : I) (x : Ξ) := (ν[p i | D]) (π x) - F i x
  have hei (i : I) : Integrable (e i) ρ :=
    (hπ.integrable_comp_of_integrable integrable_condExp).sub (hF i)
  have hce : (ν[fun y => ∑ i, p i y | D]) =ᵐ[ν] fun y => ∑ i, (ν[p i | D]) y := by
    rw [show (fun y => ∑ i, p i y) = ∑ i, p i by
      funext y
      rw [Finset.sum_apply]]
    exact (condExp_finsetSum (s := Finset.univ) (μ := ν) (fun i _ => hp i) D).trans
      (.of_forall fun y => Finset.sum_apply _ _ _)
  have he : (fun x => |(ν[fun y => ∑ i, p i y | D]) (π x) - ∑ i, F i x|) =ᵐ[ρ]
      fun x => |∑ i, e i x| := by
    filter_upwards [hπ.quasiMeasurePreserving.ae_eq_comp hce] with x hx
    change (ν[fun y => ∑ i, p i y | D]) (π x) = ∑ i, (ν[p i | D]) (π x) at hx
    simp only [e,hx,Finset.sum_sub_distrib]
  rw [integral_congr_ae he,← integral_finsetSum _ (fun i _ => (hei i).abs)]
  exact integral_mono (integrable_finsetSum _ fun i _ => hei i).abs
    (integrable_finsetSum _ fun i _ => (hei i).abs) fun _ => Finset.abs_sum_le_sum_abs _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
