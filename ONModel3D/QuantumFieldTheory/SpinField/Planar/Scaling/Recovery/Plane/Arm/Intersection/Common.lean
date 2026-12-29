module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic

/-! The common register in the physical approximation is allowed
to use all the finite sample digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Critical (Spacing)
open Filter
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Law (Words root reference)
open scoped Topology Real ComplexConjugate

variable (V : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)

def common : Set (H V) :=
  {x | ∃ (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1),
    Law.Outside V a (X ∪ Y) f ∧
      Law.op V f hf (Ultra.vector V (root a X Y hd)) = x}

def bounded (S T : Set (ℕ → Reading)) : Submodule ℂ (H V) :=
  closed (applied (ops V T) (applied (ops V S) (common V a X Y hd)))

/-- A uniform estimate for the mass of common-record events. -/
def Controlled (x : H V) : Prop :=
  ∃ C : ℝ, ∀ (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1),
    Law.Outside V a (X ∪ Y) f →
    ‖Law.op V f hf x‖ ≤ C * ‖Law.op V f hf (Ultra.vector V (root a X Y hd))‖

theorem swap {V : Ultrafilter Index} {A B : H V →L[ℂ] H V}
    (h : Commute A B) (x : H V) : A (B x) = B (A x) :=
  congrArg (fun L : H V →L[ℂ] H V => L x) h.eq

theorem controlled_common {x : H V} (hx : x ∈ common V a X Y hd) :
    Controlled V a X Y hd x := by
  obtain ⟨f,hf,_,rfl⟩ := hx
  refine ⟨1,fun g hg _ => ?_⟩
  rw [swap (Law.op_commute V g f hg hf)]
  exact ((Law.op V f hf).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (Law.norm_op V f hf) (norm_nonneg _))

theorem Controlled.read {V : Ultrafilter Index} {a : ℕ → Spacing}
    {X Y : Set ℂ} {hd : Disjoint X Y} {x : H V}
    (h : Controlled V a X Y hd x) (b : ℕ → Reading) :
    Controlled V a X Y hd (Magnetic.op V b x) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun f hf hfo => ?_⟩
  rw [swap (Law.op_read V f hf b)]
  exact ((Magnetic.op V b).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Reading.norm_operator_multiplier b V)).trans
      (hC f hf hfo))

theorem controlled_all (S T : Set (ℕ → Reading)) :
    applied (ops V T) (applied (ops V S) (common V a X Y hd)) ⊆
      {x | Controlled V a X Y hd x} := by
  rintro _ ⟨_,⟨b,_,rfl⟩,_,⟨_,⟨c,_,rfl⟩,x,hx,rfl⟩,rfl⟩
  exact ((controlled_common V a X Y hd hx).read c).read b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
end
