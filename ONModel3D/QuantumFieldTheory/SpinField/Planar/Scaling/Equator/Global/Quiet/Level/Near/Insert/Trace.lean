module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Trace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith

/-! On the Euclidean side the observations commute with the
angular integral. Multiplication by their product is a bounded
linear map on real square space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open Critical Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space)
open Dyson (Word Valid Evolution density density_abs density_ae density_deriv density_continuous
  realize_bound realize_eq rotated primitive)
open scoped ENNReal

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {c : ι → ℝ} {X : ι → Field 2 → ℝ} (hX : ∀ i, TraceAction M j (c i) (X i))
    (l : List (ℝ × ι)) (i : ι)

include hX in
theorem abs_product (w : Field 2) : |angleProduct X l w| ≤ Level.cost c l := by
  induction l with
  | nil => exact abs_one.le
  | cons p l ih =>
    rw [angleProduct_cons,abs_mul]
    exact mul_le_mul ((hX p.2).bound _) ih (abs_nonneg _) (hX p.2).nonneg

def mask (hX : ∀ i, TraceAction M j (c i) (X i)) (l : List (ℝ × ι)) :
    Lp ℝ 2 Q.toMeasure →L[ℝ] Lp ℝ 2 Q.toMeasure :=
  let hm : MemLp (angleProduct X l) ∞ Q.toMeasure := MemLp.of_bound
    (angleProduct_mem hX l).aestronglyMeasurable (Level.cost c l)
      (.of_forall fun w => (Real.norm_eq_abs _).trans_le (abs_product hX l w))
  (ContinuousLinearMap.mul ℝ ℝ).holderL Q.toMeasure ∞ 2 2 (hm.toLp _)

theorem mask_ae (U : Lp ℝ 2 Q.toMeasure) :
    ⇑(mask hX l U) =ᵐ[Q.toMeasure] fun w => angleProduct X l w * U w := by
  unfold mask
  dsimp only
  rw [ContinuousLinearMap.holderL_apply_apply]
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder _ _).trans ?_
  filter_upwards [MemLp.coeFn_toLp (show MemLp (angleProduct X l) ∞ Q.toMeasure from MemLp.of_bound
    (angleProduct_mem hX l).aestronglyMeasurable (Level.cost c l)
      (.of_forall fun w => (Real.norm_eq_abs _).trans_le (abs_product hX l w)))] with w hw
  rw [hw]
  rfl

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)

def response (r : ℝ) (k : Word) := Dyson.realize j (mask hX l (density ht (hX i) r k))

theorem initial (k : Word) : response hX l i ht 0 k = traceWord hX (combine i l k) := by
  refine realize_eq j (angleProduct_mem hX (combine i l k)) ?_
  have ha : primitive (rotated ht (Dyson.reading (hX i))) 0 = 0 := intervalIntegral.integral_same
  filter_upwards [mask_ae hX l (density ht (hX i) 0 k),density_ae ht (hX i) 0 k,
    Lp.coeFn_zero ℝ 2 Q.toMeasure] with w hw he hz
  rw [hw,he,ha,hz,Pi.zero_apply,exp_zero,one_mul,factor]

theorem estimate (hs : ∀ p ∈ l, c p.2 ≤ 1) (r : ℝ) (k : Word) :
    ‖response hX l i ht r k‖ ≤ exp (|r| * c i) * Dyson.price (c i) k := by
  have hc (j) := (hX j).nonneg
  refine realize_bound j (mul_nonneg (exp_pos _).le (Dyson.price_nonneg (hc i) _)) ?_
  filter_upwards [mask_ae hX l (density ht (hX i) r k),density_abs ht (hX i) r k] with w hw he
  rw [hw,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_product hX l w).trans (light hc hs))).trans he

theorem response_evolution (hs : ∀ p ∈ l, c p.2 ≤ 1) :
    Evolution (c i) (fun k => traceWord hX (combine i l k)) (response hX l i ht) := by
  have hd (k : Word) : Continuous fun t => response hX l i ht t ((t,())::k) :=
    (Dyson.realize j).continuous.comp ((mask hX l).continuous.comp (density_continuous ht (hX i) k))
  refine ⟨(hX i).nonneg,?_,fun {_ _} _ =>
    (hd _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self,?_,?_⟩
  · intro k _
    rw [← initial hX l i ht]
    simpa only [abs_zero,zero_mul,exp_zero,one_mul] using estimate hX l i ht hs 0 k
  · intro r k hr
    have hf (t : ℝ) : HasDerivAt (fun s => response hX l i ht s k)
        (response hX l i ht t ((t,())::k)) t :=
      ((Dyson.realize j).comp (mask hX l)).hasFDerivAt.comp_hasDerivAt t (density_deriv ht (hX i) k t)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      ((hd k).intervalIntegrable 0 r)
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.radius.1,he,initial,
      add_sub_cancel]
  · refine ⟨1,zero_le_one,fun {r k} hr => ?_⟩
    rw [one_mul,Dyson.weight]
    refine (estimate hX l i ht hs r k).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (Dyson.price_nonneg (hX i).nonneg k))
    rw [abs_of_nonneg hr.radius.1]
    linarith only [mul_nonneg (hX i).nonneg hr.radius.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end
