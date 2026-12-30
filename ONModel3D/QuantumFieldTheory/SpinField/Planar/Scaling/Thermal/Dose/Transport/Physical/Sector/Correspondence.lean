module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Classify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Simple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Angle

/-! A simultaneous labeling of all components, with inversion as the adjoint
on labels and equality of the opposite bottom energies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}
open Thermal.Exclusion.Detection.Positive.Cross.Signed (Label Sector)
open Thermal.Exclusion.Detection.Positive

variable {Γ : Type} [AddCommGroup Γ] (A : Alphabet (stabilizer M j) Γ)
    (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI
local notation "pχ" => piece h I hI

structure Correspondence (W : Sector F Γ) : Prop where
  onto : Function.Surjective W.charge
  neutral : ∀ x, Has (A.tag 0) x ↔ m x = x
  part : ∀ k x, Has (A.tag k.val) x ↔ pχ (W.charge k) x = x
  adjoint : ∀ k, W.adjoint k = W.charge (Cross.Block.opposite k)
  motion : ∀ k, (Physical.motion S h I hI).Charge (W.charge k) (W.adjoint k)

namespace Model

variable (a : Model M D Ω J (unitRadial J l p) m j)
include S g a

private theorem opposite (f : Label Γ → (F).Charge)
    (hf : ∀ k x, Has (A.tag k.val) x ↔ pχ (f k) x = x) (k : Label Γ) :
    pχ (f (Cross.Block.opposite k)) = J.push (pχ (f k)) ∧
      (F).bottom (f (Cross.Block.opposite k)) = (F).bottom (f k) := by
  obtain ⟨ψ,he,hd⟩ := charge_opposite S g h I hI a.span (f k)
  have hz := (value_bottom h I hI ψ).own
  rw [he,J.push_apply] at hz
  have hx := congrArg J.act hz
  rw [J.twice] at hx
  have hψ : ψ = f (Cross.Block.opposite k) := by
    refine charge_eq h I hI ((hf _ _).mp ?_)
    change Has (A.tag (-k.val)) _
    rw [A.neg]
    have ht := a.mirror_has ((hf k _).mpr hx)
    rwa [J.twice] at ht
  rw [← hψ]
  exact ⟨he,hd⟩

theorem correspondence (hu : SingleVacuum Ω p) :
    ∃ W : Sector F Γ, Correspondence A S h I hI W := by
  obtain ⟨f,hf,hχ⟩ := a.classify A h I hI
  have hd := a.opposite A S g h I hI f hχ
  let W : Sector F Γ := {
    charge := f
    adjoint := fun k => f (Cross.Block.opposite k)
    distinct := hf.1
    simple := fun k => fiber_simple h I hI (f k)
    positive := fun k => bottom_positive S h I hI hu a.span (f k)
    equal := fun k => (hd k).2
  }
  exact ⟨W,hf.2,a.neutral A,hχ,fun _ => rfl,
    fun k => fiber_charge S g h I hI (hd k).1⟩

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
