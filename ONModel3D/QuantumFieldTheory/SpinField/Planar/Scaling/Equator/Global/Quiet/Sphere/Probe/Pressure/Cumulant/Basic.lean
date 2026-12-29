module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Raw moments under the compact tilt differentiate by adding an
insertion and subtracting the normalization term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory

variable {Q : FieldLaw 2} {q f g k : RealTest}

def rawMoment (Q : FieldLaw 2) (q : RealTest) (l : List RealTest) : ℝ :=
  (∫ ω, (l.map (fun f => field f ω)).prod * Real.exp (field q ω) ∂Q.toMeasure) / partition Q q

theorem rawMoment_perm (Q : FieldLaw 2) (q : RealTest) {l m : List RealTest} (h : l.Perm m) :
    rawMoment Q q l = rawMoment Q q m := by
  unfold rawMoment
  congr 1
  exact integral_congr_ae (.of_forall fun ω =>
    congrArg (· * Real.exp (field q ω)) ((h.map fun f => field f ω).prod_eq))

theorem covariance_eq_rawMoment (Q : FieldLaw 2) (q f g : RealTest) :
    covariance Q q f g = rawMoment Q q [f,g] - mean Q q f * mean Q q g := by
  simp only [covariance,rawMoment,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

def cumulant (Q : FieldLaw 2) (q f g k : RealTest) : ℝ :=
  rawMoment Q q [f,g,k] - mean Q q f * rawMoment Q q [g,k] -
    mean Q q g * rawMoment Q q [f,k] - mean Q q k * rawMoment Q q [f,g] +
      2 * mean Q q f * mean Q q g * mean Q q k

private theorem continuous_product (l : List RealTest) :
    Continuous (fun ω : Field 2 => (l.map (fun f => field f ω)).prod) := by
  induction l with
  | nil => exact continuous_const
  | cons f l ih => exact (continuous_field f).mul ih

private theorem integrable_product (hr : FirstZero.RegularLaw Q) (l : List RealTest) :
    Integrable (fun ω => (l.map (fun f => field f ω)).prod) Q.toMeasure := by
  have he (ω : Field 2) : (l.map (fun f => field f ω)).prod =
      ∏ j : Fin l.length, ω (componentTest 0 (l.get j)) := by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn,List.prod_ofFn]
    rfl
  simp only [he]
  exact hr.products l.length (fun j => componentTest 0 (l.get j))

private theorem integrable_product_sq (hr : FirstZero.RegularLaw Q) (l : List RealTest) :
    Integrable (fun ω => ((l.map (fun f => field f ω)).prod)^2) Q.toMeasure := by
  simpa only [List.map_append,List.prod_append,pow_two] using integrable_product hr (l++l)

theorem rawMoment_deriv_compact (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hf : HasCompactSupport ⇑f) (l : List RealTest) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rawMoment Q (q+s • f) l)
      (rawMoment Q (q+t • f) (l++[f]) - rawMoment Q (q+t • f) l * mean Q (q+t • f) f) t := by
  have hp : HasCompactSupport ⇑(q+t • f) := hq.add hf.smul_left
  have hZ := (partition_pos_compact hr hp).ne'
  have hi : Integrable (fun ω => ((l.map (fun g => field g ω)).prod * field f ω)^2)
      Q.toMeasure := by
    simpa only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one] using integrable_product_sq hr (l++[f])
  have hnum := affine_integral_deriv hr hq hf (continuous_product l) (integrable_product_sq hr l) hi t
  refine (hnum.div (partition_deriv_compact hr hq hf t) hZ).congr_deriv ?_
  simp only [rawMoment,mean,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  field_simp [hZ]

theorem covariance_deriv_compact (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hf : HasCompactSupport ⇑f) (t : ℝ) :
    HasDerivAt (fun s : ℝ => covariance Q (q+s • f) g k)
      (cumulant Q (q+t • f) f g k) t := by
  simp_rw [covariance_eq_rawMoment]
  have hpair := rawMoment_deriv_compact hr hq hf [g,k] t
  have he : rawMoment Q (q+t • f) ([g,k]++[f]) = rawMoment Q (q+t • f) [f,g,k] :=
    rawMoment_perm _ _ (List.perm_append_comm (l₁ := [g,k]) (l₂ := [f]))
  rw [he] at hpair
  have h := hpair.sub ((mean_deriv_compact (g := g) hr hq hf t).mul
    (mean_deriv_compact (g := k) hr hq hf t))
  refine h.congr_deriv ?_
  rw [covariance_eq_rawMoment,covariance_eq_rawMoment]
  unfold cumulant
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
