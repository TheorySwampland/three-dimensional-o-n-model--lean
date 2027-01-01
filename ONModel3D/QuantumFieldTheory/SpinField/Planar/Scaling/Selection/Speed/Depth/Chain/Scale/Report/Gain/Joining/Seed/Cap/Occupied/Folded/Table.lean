module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Product

/-! A joint readout tests the product of two normal measures.
It may depend on both arguments at once. Only the numbering in
each separate argument is forgotten. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested swap)
open scoped Classical

variable {κ : Type} {F : Frame κ} (M : Spherical.Projection.Registration.Model F) (r : ℝ)
    (T : Table.Map (Graph × Graph))

def evaluate (x y : N Graph) := N.eval _ (N.product x y) T

theorem left (y : N Graph) : Tested (fun x => evaluate T x y) :=
  ⟨N.average y T,fun _ => rfl⟩

theorem right (x : N Graph) : Tested (evaluate T x) :=
  ⟨N.average x (N.pre Prod.swap measurable_swap T),fun y => Letter.Period.Magnetic.Initial.swap x y T⟩

def measured : N Graph →ₗ[ℝ] N Graph →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (evaluate T)
    (fun x y z => by rw [evaluate,evaluate,evaluate,map_add,_root_.add_apply,
      map_add,_root_.add_apply])
    (fun c x y => by rw [evaluate,evaluate,map_smul,_root_.smul_apply,
      map_smul,_root_.smul_apply])
    (fun x y z => by rw [evaluate,evaluate,evaluate,map_add,map_add,_root_.add_apply])
    (fun c x y => by rw [evaluate,evaluate,map_smul,map_smul,_root_.smul_apply])

def Invariant :=
  ∀ g f h k, inventory g = inventory f → inventory h = inventory k →
    evaluate T (M.raw r g) (M.raw r h) = evaluate T (M.raw r f) (M.raw r k)

variable {M r T} (hT : Invariant M r T)

include hT in
theorem vanish_left {x : N Graph} (hx : x ∈ kernel M r) (y : N Graph) :
    evaluate T x y = 0 := by
  obtain ⟨S,hS⟩ := left T y
  change ∀ x, evaluate T x y = N.eval _ x S at hS
  rw [hS]
  apply hx
  intro g f h
  rw [← hS,← hS]
  exact congrFun (test_raw M r (right T (M.raw r g)) (right T (M.raw r f))
    (fun k => hT g f k k h rfl)) y

include hT in
theorem vanish_right {x : N Graph} (hx : x ∈ kernel M r) (y : N Graph) :
    evaluate T y x = 0 := by
  obtain ⟨S,hS⟩ := right T y
  rw [hS]
  apply hx
  intro g f h
  rw [← hS,← hS]
  exact congrFun (test_raw M r (left T (M.raw r g)) (left T (M.raw r f))
    (fun k => hT k k g f rfl h)) y

def read : Space M r →ₗ[ℝ] Space M r →ₗ[ℝ] ℝ :=
  LinearMap.liftQ₂ (kernel M r) (kernel M r) (measured T)
    (fun _ hx => LinearMap.ext fun y => vanish_left hT hx y)
    (fun _ hx => LinearMap.ext fun y => vanish_right hT hx y)

theorem read_project (x y : N Graph) :
    read hT (project M r x) (project M r y) = evaluate T x y := rfl

theorem raw (g h : Graph) :
    evaluate T (M.raw r g) (M.raw r h) = M.price r g * M.price r h * T (g,h) := by
  simp only [evaluate,Model.raw,map_smul,_root_.smul_apply,N.product_dirac,N.eval_dirac,
    smul_eq_mul,mul_assoc,mul_left_comm]

theorem read_bound (x y : N Graph) :
    ‖read hT (project M r x) (project M r y)‖ ≤ ‖x‖ * ‖y‖ * ‖T‖ := by
  rw [read_project,evaluate]
  exact ((N.eval _ (N.product x y)).le_opNorm T).trans
    (mul_le_mul_of_nonneg_right (N.norm_product_le x y) (norm_nonneg T))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
