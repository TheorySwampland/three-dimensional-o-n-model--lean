module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial.Sweep
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Relative
import Mathlib.Tactic.Ring

/-! Angular identification of the radial density on an arbitrary
finite multigraph. Both orientations of an edge contribute their
half-rates, including when the edge has become a loop. Rotation by the
field vertex is measure preserving for the full product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial

open MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness FixedCenter.Large FixedCenter.Four
open Susceptibility.Average (Rotor)
open Scaling.Thermal.Length
open Exchange (attach matrix vector partition)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E]
    (g : NonGaussian.Bridge.Graph I E) {f : I → ℝ} (hf : 0 ≤ f)
    (q : Trail.Radius I) {u : ℝ}

def field (f p : I → ℝ) (u : ℝ) (i : I) := f i * Real.sqrt (u * p i)

omit [Fintype I] [Fintype E] in
theorem rate (hu : 0 ≤ u) (p : I → ℝ) :
    (attach g hf).weaken (Source.table p u) =
      Sum.elim (g.weaken p) (field f p u) := by
  funext e
  cases e with
  | inl e => rfl
  | inr i =>
    change f i * Real.sqrt (p i) * Real.sqrt u = f i * Real.sqrt (u * p i)
    rw [Real.sqrt_mul hu]
    ring

omit [Fintype I] [Fintype E] in
theorem relative (e : E ⊕ I) (z : Option I → Circle) :
    (attach g hf).charge e z =
      Plane.charge g.left g.right e (Rotor.relative I z) := by
  cases e with
  | inl e => exact (div_div_div_cancel_right _ _ _).symm
  | inr i => rfl

theorem angular (hu : 0 ≤ u) (p : I → ℝ) :
    NonGaussian.Bridge.vacuum (attach g hf) (Source.table p u) =
      ∫ σ, Real.exp (Plane.rotorAction g.left g.right (g.weaken p) (field f p u) σ)
        ∂LeeYang.prior I 2 := by
  let F := XY.angleWeight (Plane.charge g.left g.right)
    (Sum.elim (g.weaken p) (field f p u)) 1
  have he (z : Option I → Circle) :
      XY.angleWeight (attach g hf).charge ((attach g hf).weaken (Source.table p u)) 1 z =
        F (Rotor.relative I z) := by
    simp only [F,XY.angleWeight,relative,rate g hf hu]
  have hF : Continuous F := XY.continuous_angleWeight _ _ _
  simp only [NonGaussian.Bridge.vacuum,XY.partition,he]
  rw [Rotor.integral_relative hF,Plane.integral_points]
  simp only [F,Plane.weight_points]

variable [DecidableEq I]

theorem jump_sum (A : I → I → ℝ) (h : ∀ x y, A x y = A y x) :
    (∑ x, ∑ y, g.jump x y * A x y) = ∑ e, g.coupling e * A (g.left e) (g.right e) := by
  simp only [NonGaussian.Bridge.Prediction.jump_sum,add_mul,Finset.sum_mul,
    Finset.sum_add_distrib]
  simp only [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := E))]
  simp only [ite_mul,zero_mul,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h (g.right e)]
  ring

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem sqrt_square (r : I → ℝ) (x : I) :
    Real.sqrt (square q r x) = Real.sqrt (q.val x) * |r x| := by
  rw [square,Real.sqrt_mul (q.property.1 x),Real.sqrt_sq_eq_abs]

theorem interaction (r : I → ℝ) (σ : I → Spin 2) :
    (∑ x, ∑ y, matrix g q x y *
      ⟪Predict.joined (r,σ) x,Predict.joined (r,σ) y⟫_ℝ) / 2 =
    LayerBridge.Capacity.exchange g.left g.right (g.weaken (square q r)) σ := by
  let A := fun x y => Real.sqrt (square q r x) * Real.sqrt (square q r y) *
    ⟪(σ x).val,(σ y).val⟫_ℝ
  have hs (x y) : A x y = A y x := by
    unfold A
    rw [real_inner_comm,mul_comm (Real.sqrt (square q r x))]
  calc
    _ = ∑ x, ∑ y, g.jump x y * A x y := by
      simp only [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [matrix,Predict.joined,Predict.joined,real_inner_smul_left,real_inner_smul_right]
      simp only [A,sqrt_square]
      ring
    _ = _ := by
      rw [jump_sum g A hs,LayerBridge.Capacity.exchange]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [A,NonGaussian.Bridge.Graph.weaken]
      ring

theorem action (hu : 0 ≤ u) (f : I → ℝ) (r : I → ℝ) (σ : I → Spin 2) :
    Predict.action (matrix g q) (vector f q u) (Predict.joined (r,σ)) =
      Plane.rotorAction g.left g.right (g.weaken (square q r)) (field f (square q r) u) σ := by
  rw [Predict.action,interaction,Plane.rotorAction,LeeYang.projection]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [Predict.joined,real_inner_smul_right,field,Real.sqrt_mul hu,sqrt_square]
  have he (v : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
      ⟪EuclideanSpace.single (0 : Fin 2) a,v⟫_ℝ = a * v 0 := by
    simp [EuclideanSpace.inner_single_left]
  unfold vector
  erw [he]
  ring_nf
  rfl

theorem total (hu : 0 ≤ u) (r : I → ℝ) :
    Predict.total (matrix g q) (vector f q u) 1 r =
      NonGaussian.Bridge.vacuum (attach g hf) (Source.table (square q r) u) := by
  rw [angular g hf hu]
  simp only [Predict.total,Pi.one_apply,one_mul,action g q hu]

theorem vacuum (hu : 0 ≤ u) :
    Reads q 1 (Wick.mass (matrix g q) (vector f q u) 1) (partition g hf u) := by
  intro r hr h₁
  have h := square_mem q hr h₁
  rw [one_mul,Wick.mass,Predict.shell,total g hf q hu,Trail.lift_apply _ h.1 h.2]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial
