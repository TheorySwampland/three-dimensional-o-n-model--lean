module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Action.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Operator.Average

/-! The two conditional resets of a table are bounded operators on complex
square-integrable functions of the three records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
    (D : Table C A B)

private def joinLeft (y : (C × B) × A) : C × A × B := (y.1.1, y.2, y.1.2)

private def joinRight (y : (C × A) × B) : C × A × B := (y.1.1, y.1.2, y.2)

private theorem measurable_joinLeft : Measurable (joinLeft (C := C) (A := A) (B := B)) :=
  measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)

private theorem measurable_joinRight : Measurable (joinRight (C := C) (A := A) (B := B)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)

private theorem left_preserving :
    MeasurePreserving joinLeft ((D.ρ.compProd D.ν).compProd (D.μ.prodMkRight B)) D.law := by
  refine ⟨measurable_joinLeft, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have h : Measurable fun y : (C × B) × A => F (joinLeft y) := hF.comp measurable_joinLeft
  rw [lintegral_map hF measurable_joinLeft, Measure.lintegral_compProd h,
    Measure.lintegral_compProd h.lintegral_kernel_prod_right', law, Measure.lintegral_compProd hF]
  refine lintegral_congr fun c => ?_
  have hc : Measurable fun x : A × B => F (c, x) := hF.comp measurable_prodMk_left
  rw [Kernel.prod_apply, lintegral_prod_symm' _ hc]
  rfl

private theorem right_preserving :
    MeasurePreserving joinRight ((D.ρ.compProd D.μ).compProd (D.ν.prodMkRight A)) D.law := by
  refine ⟨measurable_joinRight, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have h : Measurable fun y : (C × A) × B => F (joinRight y) := hF.comp measurable_joinRight
  rw [lintegral_map hF measurable_joinRight, Measure.lintegral_compProd h,
    Measure.lintegral_compProd h.lintegral_kernel_prod_right', law, Measure.lintegral_compProd hF]
  refine lintegral_congr fun c => ?_
  have hc : Measurable fun x : A × B => F (c, x) := hF.comp measurable_prodMk_left
  rw [Kernel.prod_apply, lintegral_prod _ hc.aemeasurable]
  rfl

theorem lintegral_left {F : C × A × B → ENNReal} (hF : Measurable F) :
    ∫⁻ z, F z ∂D.law = ∫⁻ y, ∫⁻ a, F (y.1, a, y.2) ∂D.μ y.1 ∂(D.ρ.compProd D.ν) := by
  have h : Measurable fun y : (C × B) × A => F (joinLeft y) := hF.comp measurable_joinLeft
  rw [← D.left_preserving.map_eq, lintegral_map hF measurable_joinLeft, Measure.lintegral_compProd h]
  rfl

theorem lintegral_right {F : C × A × B → ENNReal} (hF : Measurable F) :
    ∫⁻ z, F z ∂D.law = ∫⁻ y, ∫⁻ b, F (y.1, y.2, b) ∂D.ν y.1 ∂(D.ρ.compProd D.μ) := by
  have h : Measurable fun y : (C × A) × B => F (joinRight y) := hF.comp measurable_joinRight
  rw [← D.right_preserving.map_eq, lintegral_map hF measurable_joinRight, Measure.lintegral_compProd h]
  rfl

theorem base_left : MeasurePreserving (fun z : C × A × B => (z.1, z.2.2)) D.law (D.ρ.compProd D.ν) := by
  have hm : Measurable fun z : C × A × B => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have h : Measurable fun z : C × A × B => F (z.1, z.2.2) := hF.comp hm
  rw [lintegral_map hF hm, D.lintegral_left h]
  simp only [lintegral_const, measure_univ, mul_one]

theorem base_right : MeasurePreserving (fun z : C × A × B => (z.1, z.2.1)) D.law (D.ρ.compProd D.μ) := by
  have hm : Measurable fun z : C × A × B => (z.1, z.2.1) := measurable_fst.prodMk measurable_snd.fst
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have h : Measurable fun z : C × A × B => F (z.1, z.2.1) := hF.comp hm
  rw [lintegral_map hF hm, D.lintegral_right h]
  simp only [lintegral_const, measure_univ, mul_one]

theorem exists_left : ∃ T : Lp ℂ 2 D.law →L[ℂ] Lp ℂ 2 D.law,
    ∀ (f : Lp ℂ 2 D.law) (g : C × A × B → ℂ), ⇑f =ᵐ[D.law] g → ⇑(T f) =ᵐ[D.law] D.left g := by
  let p (z : C × A × B) : C × B := (z.1, z.2.2)
  let w (z : C × A × B) : ℝ := D.r z.1 z.2.1
  have hp : Measurable p := measurable_fst.prodMk measurable_snd.snd
  have hw : Measurable w := D.measurable_r.comp (measurable_fst.prodMk measurable_snd.fst)
  exact exists_average D.left_preserving hp (fun _ _ => rfl) hw
    fun z => (abs_of_pos (D.r_pos _ _)).trans_le (D.r_le _ _)

theorem exists_right : ∃ T : Lp ℂ 2 D.law →L[ℂ] Lp ℂ 2 D.law,
    ∀ (f : Lp ℂ 2 D.law) (g : C × A × B → ℂ), ⇑f =ᵐ[D.law] g → ⇑(T f) =ᵐ[D.law] D.right g := by
  let p (z : C × A × B) : C × A := (z.1, z.2.1)
  let w (z : C × A × B) : ℝ := D.s z.1 z.2.2
  have hp : Measurable p := measurable_fst.prodMk measurable_snd.fst
  have hw : Measurable w := D.measurable_s.comp (measurable_fst.prodMk measurable_snd.snd)
  exact exists_average D.right_preserving hp (fun _ _ => rfl) hw
    fun z => (abs_of_pos (D.s_pos _ _)).trans_le (D.s_le _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table
end
