module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Line
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reversing a positive increment can only decrease its
partition in a positive background. Expand the real powers by
inserting either of the two magnetic charges at each step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Critical Filter MeasureTheory Real
open Collision (Window)
open FirstZero (Label RegularLaw)
open Sphere.Probe (partition field field_add continuous_field exp_field_abs)
open scoped ComplexConjugate Topology

variable {Q : FieldLaw 2} {a b : RealTest}

private noncomputable def term (v : RealTest) (k : ℕ) (p n : List Label) : Field 2 → ℝ := fun w =>
  Sphere.Probe.field v w ^ k * (((p.map Subtype.val).map (magnetic w)).prod *
    conj ((n.map Subtype.val).map (magnetic w)).prod).re

private theorem push_letter (v : RealTest) (k : ℕ) (p n : List Label) (f : Label) :
    (fun w => Sphere.Probe.field f.val w * term v k p n w) =
      fun w => (term v k (f::p) n w + term v k p (f::n) w)/2 := by
  funext w
  simp only [term,List.map_cons,List.prod_cons,map_mul,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  have he : (magnetic w f.val).re = Sphere.Probe.field f.val w := by
    simp [magnetic,Sphere.Probe.field]
  rw [he]
  ring

private def OrderPair (Q : FieldLaw 2) (u v : Field 2 → ℝ) : Prop :=
  Integrable u Q.toMeasure ∧ Integrable v Q.toMeasure ∧
    |∫ w, u w ∂Q.toMeasure| ≤ ∫ w, v w ∂Q.toMeasure

private theorem pair {u v u' v' : Field 2 → ℝ} (h : OrderPair Q u v) (g : OrderPair Q u' v') :
    OrderPair Q (fun w => (u w + u' w)/2) (fun w => (v w + v' w)/2) ∧
    OrderPair Q (fun w => u w - u' w) (fun w => v w + v' w) := by
  constructor
  · refine ⟨(h.1.add g.1).div_const _,(h.2.1.add g.2.1).div_const _,?_⟩
    rw [integral_div,integral_div,integral_add h.1 g.1,integral_add h.2.1 g.2.1,abs_div,
      show |(2:ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h.2.2 g.2.2)) zero_le_two
  refine ⟨h.1.sub g.1,h.2.1.add g.2.1,?_⟩
  rw [integral_sub h.1 g.1,integral_add h.2.1 g.2.1]
  exact (abs_sub _ _).trans (add_le_add h.2.2 g.2.2)

private theorem powers (hr : RegularLaw Q) (ha : Window a) (hb : Window b) (k : ℕ)
    (p n : List Label) :
    OrderPair Q (term (a-b) k p n) (term (a+b) k p n) := by
  induction k generalizing p n with
  | zero =>
    have hi := Collision.integrable_word hr.products (p.map Subtype.val) (n.map Subtype.val)
    have hh := hr.stable.nonneg p n
    rw [FirstZero.table,Collision.moment] at hh
    have hz := hh.trans_eq (integral_re hi).symm
    unfold term
    simp only [OrderPair,pow_zero,one_mul]
    exact ⟨hi.re,hi.re,(abs_of_nonneg hz).le⟩
  | succ k ih =>
    have hf (f : Label) :
        OrderPair Q (fun w => Sphere.Probe.field f.val w * term (a-b) k p n w)
          (fun w => Sphere.Probe.field f.val w * term (a+b) k p n w) := by
      rw [push_letter,push_letter]
      exact (pair (ih (f::p) n) (ih p (f::n))).1
    have hu := (pair (hf ⟨a,ha⟩) (hf ⟨b,hb⟩)).2
    have hh (w) : Sphere.Probe.field (a-b) w = Sphere.Probe.field a w - Sphere.Probe.field b w := by
      unfold Sphere.Probe.field componentTest
      rw [map_sub,map_sub]
    unfold term at hu ⊢
    simpa only [pow_succ',field_add,hh,add_mul,sub_mul,mul_assoc] using hu

private theorem series (hr : RegularLaw Q) {v : RealTest} (hv : HasCompactSupport ⇑v) :
    Tendsto (fun n : ℕ => ∫ w, ∑ k ∈ Finset.range n, Sphere.Probe.field v w ^ k / (k.factorial:ℝ) ∂Q.toMeasure)
      atTop (𝓝 (partition Q v)) := by
  have hi : Integrable (fun w => exp |Sphere.Probe.field v w|) Q.toMeasure := by
    simpa only [one_mul] using exp_field_abs hr hv 1
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi
    (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · exact (show Continuous fun w => ∑ k ∈ Finset.range n, Sphere.Probe.field v w ^ k / (k.factorial:ℝ) by
      have hh := continuous_field v
      fun_prop).aestronglyMeasurable
  · refine (norm_sum_le _ _).trans ?_
    rw [Real.exp_eq_exp_ℝ]
    refine le_trans (b := ∑ k ∈ Finset.range n, |Sphere.Probe.field v w| ^ k / (k.factorial:ℝ)) ?_
      ((NormedSpace.expSeries_div_hasSum_exp _).summable.sum_le_tsum _
        (fun _ _ => by positivity) |>.trans_eq (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq)
    exact Finset.sum_le_sum fun k _ => by rw [norm_div,norm_pow,Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tendsto_sum_nat

theorem partition_sign (hr : RegularLaw Q) (ha : Window a) (hb : Window b) :
    partition Q (a-b) ≤ partition Q (a+b) := by
  have hk (k : ℕ) : OrderPair Q (fun w => Sphere.Probe.field (a-b) w ^ k) (fun w => Sphere.Probe.field (a+b) w ^ k) := by
    have h := powers hr ha hb k [] []
    unfold term at h
    simpa using h
  refine le_of_tendsto_of_tendsto' (series hr (ha.1.sub hb.1)) (series hr (ha.1.add hb.1)) fun n => ?_
  rw [integral_finsetSum _ (fun k _ => (hk k).1.div_const _),
      integral_finsetSum _ (fun k _ => (hk k).2.1.div_const _)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_div,integral_div]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hk k).2.2) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end
