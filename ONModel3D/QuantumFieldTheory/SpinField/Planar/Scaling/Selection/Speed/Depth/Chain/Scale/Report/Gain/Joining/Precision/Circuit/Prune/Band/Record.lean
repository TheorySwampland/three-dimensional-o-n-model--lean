module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Band.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Band
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-! A true magnetic separation determines the prediction given both the exterior and the intervening band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open MeasureTheory Filter Set
open scoped Classical

open Recovery.Strong.Magnetic (record info info_le)
open Recovery.Separation (Conditional)
open QFTInfra.Foundation (Point)

variable {μ : FieldLaw 2} {A B C : Set (Point 2)} {X : Field 2 → ℝ}

theorem swap_sides (h : Conditional μ A B C) : Conditional μ B A C := by
  intro V U hv hu hV hU
  rw [mul_comm V U,mul_comm (μ.toMeasure[V | info C])]
  exact h U V hu hv hU hV

theorem barrier_rectangle (h : Conditional μ A B C) (hx : Measurable[info A] X)
    (hi : MemLp X 2 μ.toMeasure) {s t : Set (Field 2)}
    (hs : MeasurableSet[info C] s) (ht : MeasurableSet[info B] t) :
    (∫ ω in s ∩ t, μ.toMeasure[X | info C] ω ∂μ.toMeasure) =
      ∫ ω in s ∩ t, X ω ∂μ.toMeasure := by
  let Y := t.indicator (fun _ : Field 2 => (1:ℝ))
  have hY : Measurable[info B] Y := measurable_const.indicator ht
  have ht' := info_le B _ ht
  have hY' : MemLp Y 2 μ.toMeasure := (memLp_const 1).indicator ht'.nullMeasurableSet
  have h₁ := hi.integrable_mul hY'
  have h₂ := (hi.condExp one_le_two (m := info C)).integrable_mul hY'
  have hc := h X Y hx hY hi hY'
  have hd := condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp h₂
    (hY'.integrable one_le_two)
  have he (Z : Field 2 → ℝ) : (∫ ω in s, (Z*Y) ω ∂μ.toMeasure) =
      ∫ ω in s ∩ t, Z ω ∂μ.toMeasure := by
    rw [← setIntegral_indicator ht']
    exact setIntegral_congr_fun (info_le C _ hs) fun ω _ => by
      by_cases hw : ω ∈ t <;> simp [Y,hw]
  rw [← he,← he,← setIntegral_condExp (info_le C) h₂ hs,
    ← setIntegral_condExp (info_le C) h₁ hs]
  exact setIntegral_congr_ae (info_le C _ hs)
    ((hd.trans hc.symm).mono fun _ hh _ => hh)

theorem barrier_of_conditional (h : Conditional μ A B C) (hx : Measurable[info A] X)
    (hi : MemLp X 2 μ.toMeasure) :
    Barrier μ.toMeasure (info C ⊔ info B) (record C) X := by
  change μ.toMeasure[X | info C ⊔ info B] =ᵐ[μ.toMeasure] μ.toMeasure[X | info C]
  have hh : StronglyMeasurable[info C] (μ.toMeasure[X | info C]) := stronglyMeasurable_condExp
  have ht : AEStronglyMeasurable[info C ⊔ info B] (μ.toMeasure[X | info C]) μ.toMeasure :=
    (hh.mono (show info C ≤ info C ⊔ info B from le_sup_left)).aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := μ.toMeasure[X | info C])
    (sup_le (info_le C) (info_le B)) (hi.integrable one_le_two)
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ ht).symm
  intro s hs _
  exact rectangle_integral (info_le C) (info_le B) integrable_condExp
    (hi.integrable one_le_two) (fun _ _ => barrier_rectangle h hx hi) s hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
