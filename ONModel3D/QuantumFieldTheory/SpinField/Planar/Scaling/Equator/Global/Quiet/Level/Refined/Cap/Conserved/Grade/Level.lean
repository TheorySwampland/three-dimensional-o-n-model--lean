module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering
import Mathlib.Tactic.Linarith

/-! Keep all descendants in an exact radial energy space when forming the angular action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


def level (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) : Submodule ℝ (Space G Δ) where
  carrier := {u | Eigen G Δ d u}
  zero_mem' := fun _ _ => by rw [map_zero,smul_zero]
  add_mem' := fun hu hv t ht => by rw [map_add,hu t ht,hv t ht,smul_add]
  smul_mem' := fun _ _ hu t ht => by rw [map_smul,hu t ht,smul_comm]

theorem mem : x ∈ level G Δ d ↔ Eigen G Δ d x := Iff.rfl

theorem band (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) :
    level G Δ d ≤ Band G Δ d := fun _ hx => (mem.mp hx).band

theorem finite (hf : FiniteDimensional ℝ (Band G Δ d)) : FiniteDimensional ℝ (level G Δ d) :=
  FiniteDimensional.of_injective (Submodule.inclusion (band G Δ d))
    (Submodule.inclusion_injective _)

/-- Minus the plane velocity, in the orientation of the Gram generators. -/
def generator (p : ℝ) (h : i ≠ j) : level G Δ p →ₗ[ℝ] level G Δ p where
  toFun v := ⟨-angularVelocity G Δ i j v.val,
    (level G Δ p).neg_mem ((mem.mp v.property).velocity hc hb h)⟩
  map_add' u v := by
    have hd := fun (x : level G Δ p) =>
      velocity_deriv hc hb (transverse_bound hc hb) h (mem.mp x.property).band
    have he := (hd (u+v)).unique (((hd u).fun_add (hd v)).congr_of_eventuallyEq
      (Eventually.of_forall fun θ => map_add (turn G Δ i j θ) u.val v.val))
    exact Subtype.ext ((congrArg Neg.neg he).trans (neg_add ..))
  map_smul' c v := by
    have hd := fun (x : level G Δ p) =>
      velocity_deriv hc hb (transverse_bound hc hb) h (mem.mp x.property).band
    have he := (hd (c • v)).unique (((hd v).fun_const_smul c).congr_of_eventuallyEq
      (Eventually.of_forall fun θ => map_smul (turn G Δ i j θ) c v.val))
    exact Subtype.ext ((congrArg Neg.neg he).trans (smul_neg ..).symm)

theorem skew (h : i ≠ j) (u v : level G Δ p) :
    ⟪generator hc hb p h u,v⟫_ℝ = -⟪u,generator hc hb p h v⟫_ℝ := by
  have hd := fun (x : level G Δ p) =>
    velocity_deriv hc hb (transverse_bound hc hb) h (mem.mp x.property).band
  have he := (hd u).inner ℝ (hd v)
  simp only [turn_inner hc h,turn_zero hc h] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) _)
  change ⟪-angularVelocity G Δ i j u.val,v.val⟫_ℝ =
    -⟪u.val,-angularVelocity G Δ i j v.val⟫_ℝ
  rw [inner_neg_left,inner_neg_right]
  linarith only [hz]

theorem test_state (h : i ≠ j) (u : level G Δ p) (r : Fin n → Fin 2) (hz : Good z) :
    ⟪(generator hc hb p h u).val,state G Δ r z⟫_ℝ = ⟪u.val,M G Δ r z i j⟫_ℝ := by
  have he := velocity_tangent hc hb (transverse_bound hc hb) h
    (mem.mp u.property).band (raw (hz.word r))
  rw [lift_raw,vector_eq_state,M₀,lin_raw] at he
  change ⟪-angularVelocity G Δ i j u.val,_⟫_ℝ = _
  rw [inner_neg_left]
  exact (congrArg Neg.neg he).trans (neg_neg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
