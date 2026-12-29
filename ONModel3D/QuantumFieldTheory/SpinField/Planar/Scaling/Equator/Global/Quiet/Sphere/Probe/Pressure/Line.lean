module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Axial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact tests permit real affine changes of the source. Integrable
majorants for these changes use the absolute exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Real Set
open scoped Topology

variable {Q : FieldLaw 2} {q f : RealTest}

private theorem exp_field_abs (hr : FirstZero.RegularLaw Q) (hq : HasCompactSupport ⇑q) (t : ℝ) :
    Integrable (fun ω => exp |t*field q ω|) Q.toMeasure := by
  have hc : HasCompactSupport ⇑(componentTest (N := 2) 0 q) :=
    hq.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset (g := fun x : ℝ => x • EuclideanSpace.single (0:Fin 2) (1:ℝ))
        (zero_smul _ _) q)
  exact FirstZero.Identify.integrable_eval hr _ hc t

theorem partition_pos_compact (hr : FirstZero.RegularLaw Q) (hq : HasCompactSupport ⇑q) :
    0 < partition Q q := by
  have he (t : ℝ) : Integrable (fun ω => exp (t*field q ω)) Q.toMeasure :=
    (exp_field_abs hr hq t).mono' ((continuous_field q).const_mul t).rexp.aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs,abs_exp,exp_le_exp]; exact le_abs_self _)
  simpa only [partition,one_mul] using Sphere.partition_pos he 1

private theorem weighted_exp_bound (w z : ℝ) : ‖w*exp z‖ ≤ w^2+exp (2*z) := by
  rw [Real.norm_eq_abs,abs_mul,abs_exp,two_mul,exp_add]
  nlinarith only [sq_nonneg (|w|-exp z),sq_nonneg w,sq_nonneg (exp z),sq_abs w]

private theorem affine_exp_bound (x y a s : ℝ) (hs : |s| ≤ a) :
    exp (2*(x+s*y)) ≤ exp |4*x| + exp |(4*a)*y| := by
  have ha : 0 ≤ a := (abs_nonneg s).trans hs
  have hf : (4*s)*y ≤ |(4*a)*y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
      abs_of_nonneg ha]
    gcongr
  have he (u : ℝ) : exp (2*u)^2 = exp (4*u) := by
    rw [sq,← exp_add,show 2*u+2*u = 4*u by ring]
  rw [show 2*(x+s*y) = (2*x)+(2*(s*y)) by ring,exp_add]
  calc
    exp (2*x)*exp (2*(s*y)) ≤ exp (2*x)^2+exp (2*(s*y))^2 := by
      nlinarith only [sq_nonneg (exp (2*x)-exp (2*(s*y))),sq_nonneg (exp (2*x)),
        sq_nonneg (exp (2*(s*y)))]
    _ ≤ _ := by
      rw [he,he,show 4*(s*y) = (4*s)*y by ring]
      exact add_le_add (exp_le_exp.mpr (le_abs_self _)) (exp_le_exp.mpr hf)

theorem affine_integral_deriv (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hf : HasCompactSupport ⇑f)
    {v : Field 2 → ℝ} (hv : Continuous v) (h₂ : Integrable (fun ω => (v ω)^2) Q.toMeasure)
    (h₂f : Integrable (fun ω => (v ω*field f ω)^2) Q.toMeasure) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ ω, v ω * exp (field (q+s • f) ω) ∂Q.toMeasure)
      (∫ ω, (v ω * field f ω) * exp (field (q+t • f) ω) ∂Q.toMeasure) t := by
  let a := |t|+1
  let E (ω : Field 2) := exp |4*field q ω| + exp |(4*a)*field f ω|
  let F (s : ℝ) (ω : Field 2) := v ω * exp (field q ω + s*field f ω)
  let D (s : ℝ) (ω : Field 2) := (v ω*field f ω) * exp (field q ω + s*field f ω)
  have hE : Integrable E Q.toMeasure := (exp_field_abs hr hq 4).add (exp_field_abs hr hf (4*a))
  have he (s : ℝ) (hs : |s| ≤ a) (ω : Field 2) : exp (2*(field q ω+s*field f ω)) ≤ E ω :=
    affine_exp_bound _ _ a s hs
  have hs : {s : ℝ | |s| ≤ a} ∈ 𝓝 t :=
    (continuous_abs.tendsto t).eventually_le_const (lt_add_one _)
  have hc (s : ℝ) : Continuous (fun ω => exp (field q ω + s*field f ω)) :=
    ((continuous_field q).add ((continuous_field f).const_mul s)).rexp
  have hF (s : ℝ) : Continuous (F s) := hv.mul (hc s)
  have hD (s : ℝ) : Continuous (D s) := (hv.mul (continuous_field f)).mul (hc s)
  have hbound (s : ℝ) (hs : |s| ≤ a) (ω : Field 2) :
      ‖D s ω‖ ≤ (v ω*field f ω)^2+E ω :=
    (weighted_exp_bound _ _).trans (add_le_add le_rfl (he s hs ω))
  have hi : Integrable (F t) Q.toMeasure :=
    (h₂.add hE).mono' (hF t).aestronglyMeasurable (.of_forall fun ω =>
      (weighted_exp_bound _ _).trans (add_le_add le_rfl (he t (le_add_of_nonneg_right zero_le_one) ω)))
  have hd (s : ℝ) (ω : Field 2) : HasDerivAt (fun r => F r ω) (D s ω) s := by
    have h := (((hasDerivAt_id' s).mul_const (field f ω)).const_add (field q ω)).exp.const_mul (v ω)
    exact h.congr_deriv (by dsimp only [D]; ring)
  have hf' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q.toMeasure)
    (F := F) (F' := D) hs (.of_forall fun s => (hF s).aestronglyMeasurable) hi
    (hD t).aestronglyMeasurable (.of_forall fun ω s hs => hbound s hs ω) (h₂f.add hE)
    (.of_forall fun ω s _ => hd s ω)).2
  simpa only [F,D,field_add,field_smul] using hf'

theorem partition_deriv_compact (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hf : HasCompactSupport ⇑f) (t : ℝ) :
    HasDerivAt (fun s : ℝ => partition Q (q+s • f))
      (∫ ω, field f ω * exp (field (q+t • f) ω) ∂Q.toMeasure) t := by
  have h := Stress.Shear.Net.Law.integrable_power hr.products (componentTest 0 f) 2
  simpa only [one_mul,partition] using affine_integral_deriv hr hq hf (v := fun _ => 1)
    continuous_const (by simp) (by simpa only [one_mul,field] using h) t

theorem pressure_deriv_compact (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hf : HasCompactSupport ⇑f) (t : ℝ) :
    HasDerivAt (fun s : ℝ => log (partition Q (q+s • f))) (mean Q (q+t • f) f) t := by
  have hp : HasCompactSupport ⇑(q+t • f) := hq.add hf.smul_left
  exact (partition_deriv_compact hr hq hf t).log (partition_pos_compact hr hp).ne'

theorem pressure_deriv (hr : FirstZero.RegularLaw Q) (hq : Collision.Window q)
    (hf : Collision.Window f) (t : ℝ) :
    HasDerivAt (fun s : ℝ => log (partition Q (q+s • f))) (mean Q (q+t • f) f) t :=
  pressure_deriv_compact hr hq.1 hf.1 t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
