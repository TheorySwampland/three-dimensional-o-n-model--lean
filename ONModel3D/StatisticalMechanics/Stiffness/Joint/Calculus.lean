module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Test
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Newton

/-! Vector calculus of smooth tests. The divergence of a curl and the curl of a
gradient vanish, gradients are orthogonal to curls, and the Newton pairing of a
divergence reads the gradient part of a vector test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory QFTInfra.Foundation LineDeriv
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)

theorem integrable_mul (f g : RealTest) : Integrable fun y => f y * g y :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable

theorem axisDerivative_comm (i j : Fin 3) (f : RealTest) :
    axisDerivative i (axisDerivative j f) = axisDerivative j (axisDerivative i f) := by
  ext x
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  let e (k : Fin 3) : Point 2 := Pi.single k 1
  change fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i) =
    fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e j)
  rw [fderiv_clm_apply hd (by fun_prop), fderiv_clm_apply hd (by fun_prop)]
  simpa using ((f.contDiffAt 2).isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ f x) (e i) (e j)

theorem div_curl (h : Fin 3 → RealTest) : div (curl h) = 0 := by
  simp only [div, curl, Fin.sum_univ_three, map_sub, Fin.isValue, zero_add,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  rw [axisDerivative_comm 1 0, axisDerivative_comm 2 0, axisDerivative_comm 2 1]
  abel

theorem curl_grad (g : RealTest) : curl (grad g) = 0 := by
  funext i
  exact sub_eq_zero.mpr (axisDerivative_comm _ _ _)

theorem div_grad (g : RealTest) : div (grad g) = -negativeLaplace g := by
  rw [negativeLaplace, neg_neg]
  rfl

theorem tsupport_axisDerivative_subset (i : Fin 3) (f : RealTest) :
    tsupport (⇑(axisDerivative i f)) ⊆ tsupport (⇑f) :=
  SchwartzMap.tsupport_lineDerivOp_subset (Pi.single i 1 : Point 2) f

theorem compact_axisDerivative (i : Fin 3) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(axisDerivative i f)) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_axisDerivative_subset i f)

theorem compact_grad {g : RealTest} (hg : HasCompactSupport (⇑g)) : Compact (grad g) :=
  fun i => compact_axisDerivative i hg

theorem compact_curl {h : Fin 3 → RealTest} (hh : Compact h) : Compact (curl h) := fun i =>
  (compact_axisDerivative (i+1) (hh (i+2))).sub (compact_axisDerivative (i+2) (hh (i+1)))

theorem compact_div {u : Fin 3 → RealTest} (hu : Compact u) : HasCompactSupport (⇑(div u)) := by
  have he : ⇑(div u) = ∑ i, ⇑(axisDerivative i (u i)) := by
    funext y
    simp [div]
  rw [he]
  exact HasCompactSupport.finset_sum fun i _ => compact_axisDerivative i (hu i)

/-- The divergence as a linear map. -/
def divLinear : (Fin 3 → RealTest) →ₗ[ℝ] RealTest where
  toFun := div
  map_add' u v := by simp [div, Finset.sum_add_distrib]
  map_smul' c u := by simp [div, Finset.smul_sum]

/-- The curl as a linear map. -/
def curlLinear : (Fin 3 → RealTest) →ₗ[ℝ] (Fin 3 → RealTest) where
  toFun := curl
  map_add' u v := by
    funext i
    simp only [curl, Pi.add_apply, map_add]
    abel
  map_smul' c u := by
    funext i
    simp [curl, smul_sub]

/-- The gradient as a linear map. -/
def gradLinear : RealTest →ₗ[ℝ] (Fin 3 → RealTest) :=
  LinearMap.pi fun i => (axisDerivative i).toLinearMap

/-- The inner product of vector tests as a bilinear form. -/
def dotForm : (Fin 3 → RealTest) →ₗ[ℝ] (Fin 3 → RealTest) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dot
    (fun u v w => by
      simp only [dot, ← Finset.sum_add_distrib, Pi.add_apply, add_apply, add_mul]
      exact Finset.sum_congr rfl fun i _ =>
        integral_add (integrable_mul (u i) (w i)) (integrable_mul (v i) (w i)))
    (fun c u v => by
      simp only [dot, Pi.smul_apply, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
        Finset.mul_sum])
    (fun u v w => by
      simp only [dot, ← Finset.sum_add_distrib, Pi.add_apply, add_apply, mul_add]
      exact Finset.sum_congr rfl fun i _ =>
        integral_add (integrable_mul (u i) (v i)) (integrable_mul (u i) (w i)))
    (fun c u v => by
      simp only [dot, Pi.smul_apply, smul_apply, smul_eq_mul, mul_left_comm _ c,
        integral_const_mul, Finset.mul_sum])

theorem dotForm_apply (u v : Fin 3 → RealTest) : dotForm u v = dot u v := rfl

theorem dot_comm (u v : Fin 3 → RealTest) : dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem dot_add_left (u v w : Fin 3 → RealTest) : dot (u + v) w = dot u w + dot v w :=
  LinearMap.map_add₂ dotForm u v w

theorem dot_add_right (u v w : Fin 3 → RealTest) : dot u (v + w) = dot u v + dot u w :=
  (dotForm u).map_add v w

theorem dot_sub_left (u v w : Fin 3 → RealTest) : dot (u - v) w = dot u w - dot v w :=
  LinearMap.map_sub₂ dotForm u v w

theorem dot_sub_right (u v w : Fin 3 → RealTest) : dot u (v - w) = dot u v - dot u w :=
  (dotForm u).map_sub v w

theorem dot_smul_left (c : ℝ) (u v : Fin 3 → RealTest) : dot (c • u) v = c * dot u v :=
  LinearMap.map_smul₂ dotForm c u v

theorem dot_smul_right (c : ℝ) (u v : Fin 3 → RealTest) : dot u (c • v) = c * dot u v :=
  (dotForm u).map_smul c v

theorem dot_self_nonneg (u : Fin 3 → RealTest) : 0 ≤ dot u u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_self_nonneg _

/-- The Cauchy–Schwarz inequality of vector tests. -/
theorem dot_sq_le (u v : Fin 3 → RealTest) : dot u v ^ 2 ≤ dot u u * dot v v := by
  have h (t : ℝ) : 0 ≤ dot u u * (t * t) + (2 * dot u v) * t + dot v v := by
    have h1 := dot_self_nonneg (t • u + v)
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm v u] at h1
    linarith only [h1]
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith only [h2]

/-- Integration by parts of a gradient. -/
theorem dot_grad (g : RealTest) (u : Fin 3 → RealTest) :
    dot (grad g) u = -∫ y, g y * div u y := by
  have h (i : Fin 3) : (∫ y, grad g i y * u i y) = -∫ y, g y * axisDerivative i (u i) y := by
    have h1 : (∫ y, u i y * grad g i y) = -∫ y, axisDerivative i (u i) y * g y :=
      SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) (u i) g
        (Pi.single i 1 : Point 2)
    simpa only [mul_comm] using h1
  simp only [dot, h, div, sum_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_mul g (axisDerivative i (u i)),
    Finset.sum_neg_distrib]

theorem dot_grad_curl (g : RealTest) (h : Fin 3 → RealTest) : dot (grad g) (curl h) = 0 := by
  simp [dot_grad, div_curl]

/-- The Newton pairing with the divergence of a gradient. -/
theorem newtonPair_div_grad (g f : RealTest) :
    newtonPair (div (grad g)) f = -∫ y, g y * f y := by
  rw [div_grad, ← neg_one_smul ℝ (negativeLaplace g), newtonPair_smul_left, newtonPair_symm,
    Amplitude.newtonPair_negativeLaplace, neg_one_mul]
  simp only [mul_comm]

theorem newtonPair_div_curl (h : Fin 3 → RealTest) (f : RealTest) :
    newtonPair (div (curl h)) f = 0 := by
  rw [div_curl]
  simp [newtonPair]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
