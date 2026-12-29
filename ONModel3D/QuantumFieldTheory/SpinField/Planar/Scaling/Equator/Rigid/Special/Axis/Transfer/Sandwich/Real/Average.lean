module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Fubini
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A product of local time averages reads the real boundary with a separated time test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory
open Probe (Clock realValue)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {k : ℕ}

omit [CompleteSpace E] in
private theorem weighted_operator_product (w : Fin k → ℝ) (A : Fin k → E →L[ℂ] E) :
    (List.ofFn (fun i => w i • A i)).prod = (∏ i, w i) • (List.ofFn A).prod := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    have he := ih (Fin.tail w) (Fin.tail A)
    rw [show (List.ofFn (fun i : Fin n => w i.succ • A i.succ)).prod =
      (∏ i : Fin n, w i.succ) • (List.ofFn (fun i : Fin n => A i.succ)).prod from he]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem realValue_average (h : Clock C Ω) (B : Fin k → E →L[ℂ] E)
    {χ : Fin k → ℝ → ℝ} (hχ : ∀ i, Continuous (χ i)) (hc : ∀ i, HasCompactSupport (χ i)) :
    (∫ u : Fin k → ℝ, realValue C Ω B u * ((∏ i, χ i (u i) : ℝ) : ℂ)) =
      ⟪Ω,(List.ofFn (fun i => Probe.average h (hχ i) (hc i) (B i))).prod Ω⟫_ℂ := by
  let U (i : Fin k) (t : ℝ) := C (t:ℂ) * B i * C (-(t:ℂ))
  let A (i : Fin k) (t : ℝ) := χ i t • U i t
  let K (i : Fin k) := tsupport (χ i)
  let Abar (i : Fin k) := Probe.average h (hχ i) (hc i) (B i)
  have hA (i : Fin k) : Continuous (fun p : ℝ × E => A i p.1 p.2) := by
    have hR : Continuous (fun p : ℝ × E => C (-(p.1:ℂ)) p.2) := by
      have ht : Continuous (fun p : ℝ × E => (-p.1,p.2)) := continuous_fst.neg.prodMk continuous_snd
      have hj : Continuous (fun p : ℝ × E => C ((-p.1:ℝ):ℂ) p.2) := h.real_joint.comp ht
      simpa only [Complex.ofReal_neg] using hj
    have hU : Continuous (fun p : ℝ × E => U i p.1 p.2) := by
      simp only [U,mul_apply_eq_comp]
      exact h.real_joint.comp (continuous_fst.prodMk ((B i).continuous.comp hR))
    exact ((hχ i).comp continuous_fst).smul hU
  have hz (i : Fin k) (t : ℝ) (ht : t ∉ K i) : A i t = 0 := by
    change χ i t • U i t = 0
    rw [image_eq_zero_of_notMem_tsupport ht,zero_smul]
  have hK (i : Fin k) : IsCompact (K i) := hc i
  have ha (i : Fin k) (x : E) : Abar i x = ∫ t, A i t x := Probe.average_apply h (hχ i) (hc i) (B i) x
  have hi := operator_product_integrable hA hK hz Ω
  calc
    _ = ∫ u : Fin k → ℝ, ⟪Ω,(List.ofFn (fun i => A i (u i))).prod Ω⟫_ℂ := by
      refine integral_congr_ae (.of_forall fun u => ?_)
      change realValue C Ω B u * ((∏ i, χ i (u i) : ℝ) : ℂ) =
        ⟪Ω,(List.ofFn (fun i => χ i (u i) • U i (u i))).prod Ω⟫_ℂ
      rw [realValue_translates h B,weighted_operator_product]
      rw [smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,mul_comm]
      rfl
    _ = ⟪Ω, (∫ u : Fin k → ℝ, (List.ofFn (fun i => A i (u i))).prod Ω)⟫_ℂ :=
      ((innerSL ℂ Ω).restrictScalars ℝ).integral_comp_comm hi
    _ = _ := by rw [operator_product_integral Abar hA hK hz ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
