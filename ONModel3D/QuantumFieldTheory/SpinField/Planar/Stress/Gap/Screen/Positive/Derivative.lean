module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Rotation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! Differentiate one source direction and transfer its torque to the fixed longitudinal field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open LeeYang (projection continuous_projection mean partition prior)

private def arc (H F G : (V → Spin 2) → ℝ) (t : ℝ) (σ : V → Spin 2) : ℝ :=
  H σ + Real.cos t * F σ + Real.sin t * G σ

omit [Fintype E] in
private theorem log_arc {H F G : (V → Spin 2) → ℝ} (hH : Continuous H)
    (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun s => Real.log (partition (arc H F G s)))
      (-Real.sin t * mean (arc H F G t) F + Real.cos t * mean (arc H F G t) G) t := by
  let A (s : ℝ) (σ : V → Spin 2) := Real.exp (arc H F G s σ)
  let D (s : ℝ) (σ : V → Spin 2) := -Real.sin s * F σ + Real.cos s * G σ
  have h (s : ℝ) : Continuous (arc H F G s) :=
    (hH.add (continuous_const.mul hF)).add (continuous_const.mul hG)
  have hd (s : ℝ) (σ : V → Spin 2) :
      HasDerivAt (fun r => A r σ) (D s σ * A s σ) s := by
    have he : HasDerivAt (fun r => arc H F G r σ) (D s σ) s :=
      ((((Real.hasDerivAt_cos s).mul_const (F σ)).const_add (H σ)).add
        ((Real.hasDerivAt_sin s).mul_const (G σ)))
    exact he.exp.congr_deriv (mul_comm _ _)

  have hc : Continuous (Function.uncurry (fun s σ => D s σ * A s σ)) := by
    simp only [D, A, arc]
    fun_prop
  have h' := Infrared.hasDerivAt_integral_compact (μ := prior V 2)
    A _ (fun s => (h s).rexp) hc hd t
  have he : HasDerivAt (fun s => Real.log (partition (arc H F G s)))
      (mean (arc H F G t) (D t)) t :=
    h'.log (LeeYang.partition_pos (h t)).ne'
  have h₁ : Continuous (fun σ => -Real.sin t * F σ) := continuous_const.mul hF
  have h₂ : Continuous (fun σ => Real.cos t * G σ) := continuous_const.mul hG
  refine he.congr_deriv ?_
  rw [show D t = fun σ => -Real.sin t * F σ + Real.cos t * G σ by rfl,
    Capacity.mean_add _ h₁ h₂ (h t), Capacity.mean_const_mul, Capacity.mean_const_mul]

variable (x y : E → V) (J : E → ℝ) (a b : V → ℝ)

def torque (x y : E → V) (J : E → ℝ) (a b : V → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * M x y J (horizontal a b t) (vertical b t) 1 i

private theorem action_arc (t : ℝ) :
    action x y J (horizontal a b t) (vertical b t) =
      arc (action x y J a 0) (projection b 0) (projection b 1) t := by
  funext σ
  simp only [action, Slab.act, projection, horizontal, vertical, arc, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]

theorem log_turn_derivative (t : ℝ) :
    HasDerivAt (fun r => Real.log (turnZ x y J a b r)) (-torque x y J a b t) t := by
  have h := log_arc (continuous_action x y J a 0)
    (continuous_projection b 0) (continuous_projection b 1) t
  simp only [← action_arc] at h
  refine h.congr_deriv ?_
  have hm (k : Fin (2 : ℕ+)) :
      mean (action x y J (horizontal a b t) (vertical b t)) (projection b k) =
        ∑ i, b i * M x y J (horizontal a b t) (vertical b t) k i :=
    projection_mean x y J (horizontal a b t) (vertical b t) b k
  rw [hm, hm]
  have he := global_ward x y J (horizontal a b t) (vertical b t)
  unfold torque
  simp only [horizontal, vertical, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at he ⊢
  have aux {A B C : ℝ} (hh : A + B = C) : -C + B = -A := by linarith
  rw [neg_mul]
  exact aux he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
