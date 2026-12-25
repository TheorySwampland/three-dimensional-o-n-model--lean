module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableCross
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The product of the twisted partition function of one table of radii and the
ordinary partition function of another table grows when the two tables are
replaced by their maximum and minimum. Hence the logarithm of the ordinary
partition function is supermodular and the conditional ratio is nondecreasing in
the radii, research/critical-state/work/moderate.md, section 7.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

/-- The integral over the first sheet dominates the integral over the second sheet. -/
def sheetCone (I : Type) [Fintype I] : AddSubmonoid C(Bool × ((I → Circle) × (I → Circle)),ℂ) where
  carrier := {F | ∃ r s : ℝ, |s| ≤ r ∧
    (∫ z, F (true,z) ∂(XY.product I).prod (XY.product I)) = r ∧
      (∫ z, F (false,z) ∂(XY.product I).prod (XY.product I)) = s}
  zero_mem' := ⟨0,0,by simp,by simp,by simp⟩
  add_mem' := by
    rintro F G ⟨r,s,h,h1,h2⟩ ⟨r',s',h',k1,k2⟩
    have hi (H : C(Bool × ((I → Circle) × (I → Circle)),ℂ)) (b : Bool) :
        Integrable (fun z => H (b,z)) ((XY.product I).prod (XY.product I)) :=
      (H.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    refine ⟨r+r',s+s',(abs_add_le s s').trans (add_le_add h h'),?_,?_⟩
    · simp only [ContinuousMap.add_apply]
      rw [integral_add (hi F true) (hi G true), h1, k1, Complex.ofReal_add]
    · simp only [ContinuousMap.add_apply]
      rw [integral_add (hi F false) (hi G false), h2, k2, Complex.ofReal_add]

theorem isClosed_sheetCone :
    IsClosed (sheetCone I : Set C(Bool × ((I → Circle) × (I → Circle)),ℂ)) := by
  let ρ := (XY.product I).prod (XY.product I)
  have hc (b : Bool) : Continuous
      (fun F : C(Bool × ((I → Circle) × (I → Circle)),ℂ) => ∫ z, F (b,z) ∂ρ) := by
    have hi (H : C(Bool × ((I → Circle) × (I → Circle)),ℂ)) :
        Integrable (fun z => H (b,z)) ρ :=
      (H.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun F G => ?_).continuous
    rw [dist_eq_norm, ← integral_sub (hi F) (hi G), NNReal.coe_one, one_mul]
    refine (norm_integral_le_of_norm_le_const (C := dist F G) (ae_of_all _ fun z => ?_)).trans ?_
    · rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist _
    · simp
  have he : (sheetCone I : Set C(Bool × ((I → Circle) × (I → Circle)),ℂ)) =
      {F | (∫ z, F (true,z) ∂ρ).im = 0} ∩ {F | (∫ z, F (false,z) ∂ρ).im = 0} ∩
        {F | |(∫ z, F (false,z) ∂ρ).re| ≤ (∫ z, F (true,z) ∂ρ).re} := by
    ext F
    constructor
    · rintro ⟨r,s,h,h1,h2⟩
      refine ⟨⟨?_,?_⟩,?_⟩
      · exact (congrArg Complex.im h1).trans (Complex.ofReal_im _)
      · exact (congrArg Complex.im h2).trans (Complex.ofReal_im _)
      · change |(∫ z, F (false,z) ∂ρ).re| ≤ (∫ z, F (true,z) ∂ρ).re
        rw [h1, h2]
        exact h
    · rintro ⟨⟨h1,h2⟩,h⟩
      exact ⟨_,_,h,Complex.ext rfl h1,Complex.ext rfl h2⟩
  rw [he]
  exact ((isClosed_eq (Complex.continuous_im.comp (hc true)) continuous_const).inter
    (isClosed_eq (Complex.continuous_im.comp (hc false)) continuous_const)).inter
      (isClosed_le (Complex.continuous_re.comp (hc false)).abs
        (Complex.continuous_re.comp (hc true)))

omit [Fintype E] in
theorem sheet_mem (q : E → XY.Charge I) (a : E → ℝ)
    {F : C(Bool × ((I → Circle) × (I → Circle)),ℂ)}
    (hF : F ∈ Submonoid.closure (Set.range (sheet q a))) (c : ℝ) (hc : 0 ≤ c) :
    (c : ℂ) • F ∈ sheetCone I := by
  obtain ⟨Q,r,s,hs,hQ,h1,h2⟩ := sheet_monomial q a hF
  have hi : conj (∫ x, Q x ∂XY.product I) = r * ∫ x, Q x ∂XY.product I := by
    rw [← integral_conj]
    simp only [hQ, integral_const_mul]
    rw [integral_inv_eq_self (fun x => Q x) (XY.product I)]
  have hp : (r : ℂ) * ((∫ x, Q x ∂XY.product I) * ∫ x, Q x ∂XY.product I) =
      (Complex.normSq (∫ x, Q x ∂XY.product I) : ℝ) := by
    rw [← mul_assoc, ← hi, Complex.normSq_eq_conj_mul_self]
  let m := Complex.normSq (∫ x, Q x ∂XY.product I)
  have hm : 0 ≤ m := Complex.normSq_nonneg _
  have hp' : (∫ z : (I → Circle) × (I → Circle), Q z.1 * Q z.2
      ∂(XY.product I).prod (XY.product I)) =
        (∫ x, Q x ∂XY.product I) * ∫ x, Q x ∂XY.product I := integral_prod_mul _ _
  refine ⟨c*m,s*(c*m),?_,?_,?_⟩
  · rcases hs with rfl | rfl <;> simp [abs_of_nonneg hc, abs_of_nonneg hm]
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, h1, integral_const_mul, hp', hp]
    push_cast
    rfl
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, h2, integral_const_mul, hp', hp]
    push_cast
    ring

/-- The two partition functions as one integral over the sum and the difference of the angles. -/
theorem integral_cross (q : E → XY.Charge I) (A B a : E → ℝ) :
    (∫ z : (I → Circle) × (I → Circle), Complex.exp (∑ e,
      (((A e + B e : ℝ) : ℂ) * (shifted (q e) (a e / 2) z.1 * shifted (q e) (a e / 2) z.2) +
        ((A e - B e : ℝ) : ℂ) * -(crossing (q e) (a e / 2) z.1 * crossing (q e) (a e / 2) z.2)))
      ∂(XY.product I).prod (XY.product I)) = tablePartition q A a * tablePartition q B 0 := by
  let ρ := (XY.product I).prod (XY.product I)
  let K (z : (I → Circle) × (I → Circle)) := tableWeight q B 0 z.1 * tableWeight q A a z.2
  have hK : Continuous K := ((continuous_tableWeight q B 0).comp continuous_fst).mul
    ((continuous_tableWeight q A a).comp continuous_snd)
  have hd := XY.doubleAngles_preserving I
  have he : (∫ z, K (XY.doubleAngles I z) ∂ρ) = ∫ z, K z ∂ρ := by
    rw [← integral_map hd.aemeasurable hK.aestronglyMeasurable, hd.map_eq]
  have hr : (∫ z, K z ∂ρ) = tablePartition q B 0 * tablePartition q A a := integral_prod_mul _ _
  rw [mul_comm, ← hr, ← he]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change _ = tableWeight q B 0 (z.1/z.2) * tableWeight q A a (z.1*z.2)
  simp only [tableWeight, ← Complex.exp_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  have h1 := shifted_mul (q e) (a e / 2) (a e / 2) z.1 z.2
  have h2 := shifted_div (q e) (a e / 2) (a e / 2) z.1 z.2
  rw [add_halves] at h1
  rw [sub_self] at h2
  rw [Pi.zero_apply, h1, h2]
  push_cast
  ring

/-- The product of a twisted and an ordinary partition function is nondecreasing in the sum
and in the difference of the couplings. -/
theorem partition_cross_le (q : E → XY.Charge I) {A B A' B' : E → ℝ} (a : E → ℝ)
    (h1 : ∀ e, |A e + B e| ≤ A' e + B' e) (h2 : ∀ e, |A e - B e| ≤ A' e - B' e) :
    (tablePartition q A a * tablePartition q B 0).re ≤
      (tablePartition q A' a * tablePartition q B' 0).re := by
  let c (t : (E × Bool) × Bool) : ℝ :=
    if t.1.2 then (if t.2 then ((A' t.1.1 - B' t.1.1) - (A t.1.1 - B t.1.1)) / 2
        else ((A' t.1.1 - B' t.1.1) + (A t.1.1 - B t.1.1)) / 2)
      else (if t.2 then ((A' t.1.1 + B' t.1.1) - (A t.1.1 + B t.1.1)) / 2
        else ((A' t.1.1 + B' t.1.1) + (A t.1.1 + B t.1.1)) / 2)
  have hc (t) : 0 ≤ c t := by
    obtain ⟨⟨e,k⟩,b⟩ := t
    have k1 := abs_le.mp (h1 e)
    have k2 := abs_le.mp (h2 e)
    cases k <;> cases b <;> simp only [c, ite_true, Bool.false_eq_true, ite_false] <;>
      linarith only [k1.1, k1.2, k2.1, k2.2]
  obtain ⟨r,s,hs,hr,hs'⟩ := exp_mem (S := Set.range (sheet q fun e => a e / 2)) (sheetCone I)
    isClosed_sheetCone (fun F hF r hr => sheet_mem q _ hF r hr) Finset.univ c hc
      (sheet q fun e => a e / 2) (fun t => ⟨t,rfl⟩)
  rw [← integral_cross, ← integral_cross]
  have e1 : (∫ z : (I → Circle) × (I → Circle), Complex.exp (∑ e,
      (((A' e + B' e : ℝ) : ℂ) * (shifted (q e) (a e / 2) z.1 * shifted (q e) (a e / 2) z.2) +
        ((A' e - B' e : ℝ) : ℂ) * -(crossing (q e) (a e / 2) z.1 * crossing (q e) (a e / 2) z.2)))
      ∂(XY.product I).prod (XY.product I)) = r := by
    rw [← hr]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ContinuousMap.coe_mk, Fintype.sum_prod_type, Fintype.sum_bool, sheet, c]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    simp
    ring
  have e2 : (∫ z : (I → Circle) × (I → Circle), Complex.exp (∑ e,
      (((A e + B e : ℝ) : ℂ) * (shifted (q e) (a e / 2) z.1 * shifted (q e) (a e / 2) z.2) +
        ((A e - B e : ℝ) : ℂ) * -(crossing (q e) (a e / 2) z.1 * crossing (q e) (a e / 2) z.2)))
      ∂(XY.product I).prod (XY.product I)) = s := by
    rw [← hs']
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ContinuousMap.coe_mk, Fintype.sum_prod_type, Fintype.sum_bool, sheet, c]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    simp
    ring
  rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re]
  exact (le_abs_self s).trans hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
