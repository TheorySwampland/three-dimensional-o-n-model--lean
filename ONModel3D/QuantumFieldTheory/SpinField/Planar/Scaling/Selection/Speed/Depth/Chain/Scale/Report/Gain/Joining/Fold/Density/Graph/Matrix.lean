module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Definition
import Mathlib.Tactic.Ring

/-! Differentiate the formal inverse identity at all arguments. Its zeroth-order certificate is taken at the origin of the same physical realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Arm (Graded)
open scoped Classical Topology

variable {κ α β X : Type} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {M : X → Matrix κ κ Direction} {p : Multiset α → X → Direction}
    {W : Cut.Wall α β κ}

def derivative (M : X → Matrix κ κ Direction) (x y : X) :=
  Matrix.of fun i j => tangent (fun z => M z i j) x y

omit [DecidableEq κ] in
theorem product (hM : ∀ i j, Graded (fun z => M z i j))
    {U : X → Matrix κ κ Direction} (hU : ∀ i j, Graded (fun z => U z i j))
    (x y : X) :
    derivative (fun z => M z * U z) x y =
      derivative M x y * U x + M x * derivative U x y := by
  refine Matrix.ext fun i j => ?_
  have hg (u : κ) (_ : u ∈ (univ : Finset κ)) :=
    (hM i u).mul (hU u j)
  simp only [derivative,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [tangent_sum hg,← sum_add_distrib]
  exact sum_congr rfl fun u _ => tangent_mul (hM i u) (hU u j) x y

theorem inverse (hM : ∀ i j, Graded (fun z => M z i j)) (U : Matrix κ κ ℝ)
    (h : U * (M 0).map (coeff 0) = 1) (x y : X) :
    derivative (fun z => Arm.inverse (M z)) x y =
      -(Arm.inverse (M x) * derivative M x y * Arm.inverse (M x)) := by
  let G := fun z => Arm.inverse (M z)
  have hg : ∀ i j, Graded (fun z => G z i j) := Graded.inverse hM
  have h₀ : ∀ z, M z * G z = 1 := Arm.inverse_all hM U h
  have h₁ : derivative (fun z => M z * G z) x y = 0 := by
    rw [show (fun z => M z * G z) = (fun _ => 1) from funext h₀]
    refine Matrix.ext fun i j => ?_
    exact tangent_const _ x y
  rw [product hM hg x y] at h₁
  have h₂ : G x * M x = 1 := mul_eq_one_comm.mp (h₀ x)
  have hh := congrArg (fun v => G x * v) h₁
  rw [mul_add,← mul_assoc,← mul_assoc,h₂,one_mul,mul_zero] at hh
  exact eq_neg_of_add_eq_zero_right hh

omit [Fintype κ] [DecidableEq κ] in
theorem mean (hp : ∀ w, Graded (p w)) (P : Cut.Program α β) (x y : X) :
    tangent (fun z => P.mean C (fun w => p w z)) x y =
      P.mean C (fun w => tangent (p w) x y) := by
  unfold Cut.Program.mean
  have hg (i : P.I) (_ : i ∈ (univ : Finset P.I)) :=
    (Graded.constant (P.weight i)).mul (hp (P.free i))
  rw [tangent_sum hg]
  refine sum_congr rfl fun i _ => ?_
  rw [tangent_mul (Graded.constant _) (hp _),tangent_const,zero_mul,zero_add]

theorem gate_tangent (hp : ∀ w, Graded (p w)) (hs : W.Stable (fun w => p w 0))
    (x y : X) (i j : κ) :
    tangent (fun z => Arm.inverse (W.matrix C (fun w => p w z)) i j) x y =
      gate W (fun w => p w x) (fun w => tangent (p w) x y) i j := by
  let F := fun z => W.matrix C (fun w => p w z)
  have hf : ∀ i j, Graded (fun z => F z i j) :=
    fun i j => Cut.Program.mean_graded hp ((W.outside i).mul (W.inside j))
  have he : derivative F x y = W.matrix C (fun w => tangent (p w) x y) := by
    refine Matrix.ext fun i j => ?_
    exact mean hp ((W.outside i).mul (W.inside j)) x y
  have hu := inverse hf _ hs.2.1 x y
  rw [he] at hu
  exact congrArg (fun V => V i j) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
