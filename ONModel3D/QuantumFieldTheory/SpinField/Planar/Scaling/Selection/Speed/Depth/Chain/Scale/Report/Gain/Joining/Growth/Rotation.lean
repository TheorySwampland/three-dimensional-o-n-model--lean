module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Tilt
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt

/-! Use the same rotation of the input spin field for the tilt and the private
letters. The tilt normalization is unchanged under this reindexing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth


open Finset
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I Ω : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A Ω} {l : ℕ} {f : (∀ i, A i) → ℝ}

open MeasureTheory
open Joining.Shield.Frontier (Sample Display)
open Joining.Shield.Frontier.Letter (weight_mean)

variable [MeasurableSpace Ω] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : SpinConfiguration 2 → Ω}
    {μ : Measure (Ω × (∀ i, A i))} {p : (∀ i, A i) → ℝ} {C : ℝ} {w : Ω × (∀ i, A i) → ℝ}

theorem rotate_tilt (h : Sample ν π K μ) (hw : Measurable w)
    (hc : 0 < C) (hu : ∀ x, 0 < w x ∧ w x ≤ C)
    (he : ∀ σ x y, Earlier K l x y → w (σ,x) = w (σ,y))
    (hd : Display (μ.tilted (fun x => Real.log (w x))) Prod.snd p)
    {T : SpinConfiguration 2 → SpinConfiguration 2}
    (ht : MeasurePreserving T ν.toMeasure ν.toMeasure)
    {u : Equiv.Perm (∀ i, A i)} {v : Equiv.Perm I}
    (hs : ∀ σ, Permutes K l (π σ) (π (T σ)) u v)
    (hr : ∀ σ x, w (π σ,x) = w (π (T σ),u x))
    (f : (∀ i, A i) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (ha : ∀ x y, Earlier K l x y → f x = f y) :
    (∑ x, p x * f (u x)) = ∑ x, p x * f x := by
  rw [← hd.law (fun x => f (u x)),← hd.law f,integral_tilted,integral_tilted]
  simp only [Real.exp_log (hu _).1,smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rw [weight_mean h hw hc hu _ (fun x => hf (u x)),weight_mean h hw hc hu f hf]
  refine congrArg (· / ∫ x, w x ∂μ) ?_
  let g (σ : SpinConfiguration 2) := (K.law (π σ)).mean fun x => w (π σ,x) * f x
  have hm : Measurable g := by
    refine Finset.measurable_fun_sum _ fun x _ => Measurable.mul ?_ ?_
    · exact Finset.measurable_fun_prod _ fun i _ => (h.rows i x).comp h.measurable
    exact (hw.comp (h.measurable.prodMk measurable_const)).mul measurable_const
  calc
    _ = ∫ σ, g (T σ) ∂ν.toMeasure := by
      apply integral_congr_ae
      refine .of_forall fun σ => (hs σ).mean ?_ ?_ ?_
      · intro x y heq
        rw [he _ x y heq,ha _ _ ((hs σ).prior x y heq)]
      · intro x y heq
        rw [he _ x y heq,ha x y heq]
      intro x
      rw [hr]
    _ = ∫ σ, g σ ∂ν.toMeasure := by
      conv_rhs => rw [← ht.map_eq]
      exact (integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
