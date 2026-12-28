module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Plane

/-! # A freely signed horizontal profile and its quarter turn -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type}
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

def choice (c : Bool) (s : V → Bool) : V → Bool :=
  if c then s else fun i => !(s i)

theorem choice_apply (c : Bool) (s : V → Bool) (i : V) :
    sign (choice c s i) = sign c * sign (s i) := by
  cases c <;> cases hs : s i <;> simp [choice,hs,sign]

theorem choice_twice (c : Bool) : Function.Involutive (choice c (V := V)) := by
  intro s
  cases c <;> simp [choice]

def axial (i : V) (f : V → V) (a : V → Circle) (r s : V → Bool) : V → Circle :=
  if r i then orient f a s else fun k => -orient f a (choice false s) k

theorem axial_re (i : V) (f : V → V) (a : V → Circle) (r s : V → Bool) (k : V) :
    XY.re (axial i f a r s k) = XY.re (a k) * sign (r i) := by
  have h (c) := congrFun (re_orient f a c) k
  simp only [Function.comp_apply] at h
  cases e : r i
  · rw [axial,ite_eq_right (by simp [e]),Stress.Fixed.Construction.WallGate.Hole.neg_re,h]
    simp [sign]
  simp [axial,e,h,sign]

theorem axial_im (i : V) (f : V → V) (a : V → Circle) (r s : V → Bool) (k : V) :
    XY.im (axial i f a r s k) = |XY.im (a k)| * sign (s (f k)) := by
  have h (c) := congrFun (im_orient f a c) k
  simp only [Function.comp_apply,labels] at h
  have hm (w : Circle) : XY.im (-w) = -XY.im w := by simp [XY.im]
  cases e : r i <;> simp [axial,e,hm,h,choice_apply,show sign false = -1 by rfl]

theorem axial_choice (i : V) (f : V → V) (a : V → Circle) (r s : V → Bool) :
    axial i f a r (choice (r i) s) =
      if r i then orient f a s else fun k => -orient f a s k := by
  cases e : r i <;> simp [axial,e,choice]

theorem axial_congr {r r' s s' : V → Bool} (i : V) (f : V → V) (a : V → Circle) (k : V)
    (hr : r i = r' i) (hs : s (f k) = s' (f k)) :
    axial i f a r s k = axial i f a r' s' k := by
  apply Circle.ext
  apply Complex.ext
  · exact (axial_re _ _ _ _ _ _).trans (by rw [hr,← axial_re i f a r' s']; rfl)
  exact (axial_im _ _ _ _ _ _).trans (by rw [hs,← axial_im i f a r' s']; rfl)

def twirl (b : V → Circle) := fun k => quarter⁻¹ * b k

theorem twirl_re (b : V → Circle) (k : V) :
    XY.re (twirl b k) = XY.im (b k) := by
  rw [twirl,mul_comm,← div_eq_mul_inv,re_div_quarter]

theorem twirl_im (b : V → Circle) (k : V) :
    XY.im (twirl b k) = -XY.re (b k) := by
  simp [twirl,XY.re,XY.im,coe_quarter,Complex.inv_I]

theorem abs_re (a : V → Circle) (k : V) : |XY.re (a k)| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
