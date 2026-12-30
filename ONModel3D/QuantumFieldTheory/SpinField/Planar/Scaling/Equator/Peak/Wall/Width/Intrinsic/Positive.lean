module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Capture
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith

/-! A unitary preserving the cone is determined by its action on the two sides
of a conditional product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Thermal.Dose.Transport.Physical
open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut)
open MeasureTheory
open scoped InnerProductSpace

/-- The distribution of all restrictions determines a nonnegative vector. -/
theorem positive_eq_of_cuts {X : Type*} [MeasurableSpace X] {μ : Measure X} {x y : Lp ℂ 2 μ}
    (hx : x ∈ positive μ) (hy : y ∈ positive μ)
    (he : ∀ s hs, ⟪cut μ s hs x, x⟫_ℂ = ⟪cut μ s hs y, y⟫_ℂ) : x = y := by
  have ha : (fun z => ⟪x z, x z⟫_ℂ) =ᵐ[μ] (fun z => ⟪y z, y z⟫_ℂ) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L2.integrable_inner x x)
      (L2.integrable_inner y y) fun s hs _ => ?_
    rw [← inner_cut s hs x x, ← inner_cut s hs y y, he]
  apply Lp.ext
  filter_upwards [hx, hy, ha] with z h₁ h₂ h₃
  have h := congrArg Complex.re h₃
  simp only [RCLike.inner_apply', Complex.mul_re, Complex.conj_re, Complex.conj_im,
    h₁.2, h₂.2, neg_zero, zero_mul, sub_zero] at h
  exact Complex.ext (by nlinarith [h₁.1, h₂.1]) (h₁.2.trans h₂.2.symm)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {X Y : Set ℂ}

/-- A cone-preserving unitary that commutes with the restrictions on both sides is trivial. -/
theorem identity_of_sides (B : Board M D P X Y) (hD : D.commutant = D)
    (U : H ≃ₗᵢ[ℂ] H) (hp : ∀ x ∈ P, U x ∈ P)
    (h₁ : ∀ s hs, Commute U.toLinearIsometry.toContinuousLinearMap
      (B.E.conjStarAlgEquiv (cut B.T.law (sideA ⁻¹' s) (sideA_measurable hs))))
    (h₂ : ∀ s hs, Commute U.toLinearIsometry.toContinuousLinearMap
      (B.E.conjStarAlgEquiv (cut B.T.law (sideB ⁻¹' s) (sideB_measurable hs)))) :
    ∀ x, U x = x := by
  let A := U.toLinearIsometry.toContinuousLinearMap
  have hc := B.flat_cut hD.ge (B.capture hD h₁ h₂)
  have h : B.flat A = 1 := by
    refine ext_positive fun x hx => positive_eq_of_cuts ((B.flat_keeps.mpr hp) _ hx) hx fun s hs => ?_
    have he : cut B.T.law s hs (B.flat A x) = B.flat A (cut B.T.law s hs x) :=
      DFunLike.congr_fun (hc s hs).eq.symm x
    change ⟪_, B.flat A x⟫_ℂ = ⟪cut B.T.law s hs x, x⟫_ℂ
    rw [he, ← B.E.inner_map_map, B.flat_apply, B.flat_apply]
    exact (U.inner_map_map _ _).trans (B.E.inner_map_map _ _)
  intro x
  obtain ⟨y, rfl⟩ := B.E.surjective x
  change A (B.E y) = _
  rw [← B.flat_apply, h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
