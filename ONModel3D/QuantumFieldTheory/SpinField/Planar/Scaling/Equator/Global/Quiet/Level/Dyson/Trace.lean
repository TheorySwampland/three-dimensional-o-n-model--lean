module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Evolution
import Mathlib.Tactic.Linarith

/-! Projection of the exponential density gives an evolution starting
at the physical words of the bounded trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open Critical MeasureTheory Real Set
open Recovery.Plane (space project planeSpace)

variable {Q : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def realize (j : space Q →ₗᵢ[ℂ] H) : Lp ℝ 2 Q.toMeasure →L[ℝ] H :=
  (j.toContinuousLinearMap.restrictScalars ℝ).comp
    (((project Q).restrictScalars ℝ).comp (Complex.ofRealCLM.compLpL 2 Q.toMeasure))

theorem realize_eq (j : space Q →ₗᵢ[ℂ] H) {x : Lp ℝ 2 Q.toMeasure} {f : Field 2 → ℝ}
    (hf : MemLp f 2 Q.toMeasure) (he : ⇑x =ᵐ[Q.toMeasure] f) :
    realize j x = j (project Q (lift hf)) := by
  refine congrArg j (congrArg (project Q) (Lp.ext ?_))
  exact (Complex.ofRealCLM.coeFn_compLp' x).trans
    ((he.fun_comp Complex.ofRealCLM).trans (lift_ae hf).symm)

theorem realize_bound (j : space Q →ₗᵢ[ℂ] H) {x : Lp ℝ 2 Q.toMeasure} {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ᵐ w ∂Q.toMeasure, |x w| ≤ K) : ‖realize j x‖ ≤ K := by
  let y := (Complex.ofRealCLM.compLpL 2 Q.toMeasure) x
  change ‖j (project Q y)‖ ≤ K
  rw [j.norm_map]
  have hb : ∀ᵐ w ∂Q.toMeasure, ‖y w‖ ≤ K := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp' x,hk] with w hw h
    change y w = (x w : ℂ) at hw
    rw [hw,Complex.norm_real,Real.norm_eq_abs]
    exact h
  exact ((planeSpace Q).norm_orthogonalProjectionOnto_apply_le y).trans
    ((Lp.norm_le_of_ae_bound hK hb).trans_eq (by simp [measureUnivNNReal]))

variable [CompleteSpace H] (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H} {c : ℝ}
    {X : Field 2 → ℝ} (h : TraceAction M j c X)

def tracePath (r : ℝ) (l : Word) : H := realize j (density ht h r l)

theorem trace_initial (l : Word) :
    tracePath ht h 0 l =
      traceWord (X := fun _ : Unit => X) (c := fun _ => c) (fun _ => h) l := by
  refine realize_eq j (angleProduct_mem (X := fun _ : Unit => X) (c := fun _ => c) (fun _ => h) l) ?_
  have ha : primitive (rotated ht (reading h)) 0 = 0 := intervalIntegral.integral_same
  filter_upwards [density_ae ht h 0 l,Lp.coeFn_zero ℝ 2 Q.toMeasure] with w he hz
  rw [he,ha,hz,Pi.zero_apply,exp_zero,one_mul]
  rfl

theorem trace_bound (r : ℝ) (l : Word) :
    ‖tracePath ht h r l‖ ≤ exp (|r| * c) * price c l :=
  realize_bound j (mul_nonneg (exp_pos _).le (price_nonneg h.nonneg l)) (density_abs ht h r l)

theorem trace_evolution :
    Evolution c (traceWord (X := fun _ : Unit => X) (c := fun _ => c) (fun _ => h))
      (tracePath ht h) := by
  have hd (l : Word) : Continuous fun t => tracePath ht h t ((t,())::l) :=
    (realize j).continuous.comp (density_continuous ht h l)
  refine ⟨h.nonneg,?_,fun {r l} _ => (hd l).continuousOn.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self,?_,?_⟩
  · intro l _
    rw [← trace_initial ht h]
    simpa only [abs_zero,zero_mul,exp_zero,one_mul] using trace_bound ht h 0 l
  · intro r l hr
    have hf (t : ℝ) : HasDerivAt (fun s => tracePath ht h s l) (tracePath ht h t ((t,())::l)) t :=
      (realize j).hasFDerivAt.comp_hasDerivAt t (density_deriv ht h l t)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      ((hd l).intervalIntegrable 0 r)
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.radius.1,he,trace_initial,
      add_sub_cancel]
  · refine ⟨1,zero_le_one,fun {r l} hr => ?_⟩
    rw [one_mul,weight]
    refine (trace_bound ht h r l).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (price_nonneg h.nonneg l))
    rw [abs_of_nonneg hr.radius.1]
    linarith only [mul_nonneg h.nonneg hr.radius.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson
