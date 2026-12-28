module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Action
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound

/-! The relative-angle partition ratio is monotone in all the bonds and both source strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open FixedCenter.Large.Plane (re_points im_points)

def horizontal (a b : V → ℝ) (t : ℝ) := a + Real.cos t • b
def vertical (b : V → ℝ) (t : ℝ) := Real.sin t • b

def turnZ (x y : E → V) (J : E → ℝ) (a b : V → ℝ) (t : ℝ) : ℝ :=
  Z x y J (horizontal a b t) (vertical b t)

variable (x y : E → V) (J : E → ℝ) (a b : V → ℝ)

theorem turnZ_zero : turnZ x y J a b 0 = Z x y J (a+b) 0 := by
  simp [turnZ, horizontal, vertical]

theorem turnZ_half : turnZ x y J a b (Real.pi/2) = Z x y J a b := by
  simp [turnZ, horizontal, vertical]

theorem turnZ_pos (t : ℝ) : 0 < turnZ x y J a b t := Z_pos _ _ _ _ _

theorem real_rotate (z : Circle) (t : ℝ) :
    XY.re (z * Circle.exp (-t)) = Real.cos t * XY.re z + Real.sin t * XY.im z := by
  simp only [XY.re, XY.im, Circle.coe_mul, Circle.coe_exp, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

private def charges : E ⊕ V ⊕ V → XY.Charge V :=
  Sum.elim (Twist.edgeCharge x y) (Sum.elim XY.evaluation XY.evaluation)

private def turn (t : ℝ) : E ⊕ V ⊕ V → Circle := Sum.elim 1 (Sum.elim 1 (fun _ => Circle.exp (-t)))

private theorem turnZ_eq (t : ℝ) :
    turnZ x y J a b t =
      XY.partition (charges x y) (Sum.elim J (Sum.elim a b)) (turn t) := by
  rw [XY.partition, ← (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding]
  unfold turnZ Z LeeYang.partition
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he (i : V) : XY.evaluation i (XY.points V σ) = XY.points V σ i := rfl
  have hi (e : E) : XY.re (XY.points V σ (x e) / XY.points V σ (y e)) =
      ⟪(σ (x e)).val,(σ (y e)).val⟫_ℝ := (XY.inner_eq _ _).symm
  simp only [XY.angleWeight, charges, turn, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.one_apply, Twist.edgeCharge_apply, he, mul_one, real_rotate, re_points, im_points, hi,
    action, horizontal, vertical, Slab.act, Capacity.exchange, LeeYang.projection, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib, add_assoc]
  simp only [mul_assoc, mul_comm]

private theorem aligned_eq :
    Z x y J (a+b) 0 = XY.partition (charges x y) (Sum.elim J (Sum.elim a b)) 1 := by
  rw [← turnZ_zero, turnZ_eq]
  have h : turn (E := E) (V := V) 0 = 1 := by
    funext e
    rcases e with e | (i | i) <;> simp [turn]
  rw [h]

variable {J a b} {J' : E → ℝ} {a' b' : V → ℝ}

theorem turnZ_le (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    turnZ x y J a b t ≤ Z x y J (a+b) 0 := by
  rw [turnZ_eq, aligned_eq]
  exact Twist.partition_le _ (Sum.rec (fun e => hJ e)
    (Sum.rec (fun i => ha i) (fun i => hb i))) _

theorem turnZ_ratio (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : J ≤ J') (hv : a ≤ a') (hw : b ≤ b') (t : ℝ) :
    turnZ x y J' a' b' t * Z x y J (a+b) 0 ≤
      Z x y J' (a'+b') 0 * turnZ x y J a b t := by
  rw [turnZ_eq, turnZ_eq, aligned_eq, aligned_eq]
  exact Twist.partition_ratio _ (Sum.rec (fun e => hJ e)
    (Sum.rec (fun i => ha i) (fun i => hb i)))
    (Sum.rec (fun e => hu e) (Sum.rec (fun i => hv i) (fun i => hw i))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
