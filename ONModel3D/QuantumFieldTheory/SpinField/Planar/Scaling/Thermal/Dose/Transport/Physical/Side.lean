module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Reset
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Couple
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign

/-! A change of sign by a multiplier cannot move an operator of one hole into the other
one when the new operator keeps the cone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (Code cut)
open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {X Y : Set ℂ}

namespace Board

variable (B : Board M D P X Y)

/-- An operator of the space in the coordinates of the board. -/
@[expose] noncomputable def flat (A : H →L[ℂ] H) : Lp ℂ 2 B.T.law →L[ℂ] Lp ℂ 2 B.T.law :=
  B.E.conjStarAlgEquiv.symm A

theorem flat_apply (A : H →L[ℂ] H) (f : Lp ℂ 2 B.T.law) : B.E (B.flat A f) = A (B.E f) := by
  have h := B.E.conjStarAlgEquiv.apply_symm_apply A
  have h' := DFunLike.congr_fun h (B.E f)
  rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply] at h'

theorem flat_mul (A A' : H →L[ℂ] H) : B.flat (A * A') = B.flat A * B.flat A' := map_mul _ _ _
theorem flat_adjoint (A : H →L[ℂ] H) : (B.flat A).adjoint = B.flat A.adjoint :=
  (map_star B.E.conjStarAlgEquiv.symm A).symm
theorem flat_one : B.flat 1 = 1 := map_one _

theorem flat_commute {A A' : H →L[ℂ] H} : Commute (B.flat A) (B.flat A') ↔ Commute A A' := by
  change B.flat A * B.flat A' = B.flat A' * B.flat A ↔ A * A' = A' * A
  rw [← flat_mul, ← flat_mul]
  exact B.E.conjStarAlgEquiv.symm.injective.eq_iff

theorem flat_back (T : Lp ℂ 2 B.T.law →L[ℂ] Lp ℂ 2 B.T.law) : B.flat (B.E.conjStarAlgEquiv T) = T :=
  B.E.conjStarAlgEquiv.symm_apply_apply T

theorem flat_keeps {A : H →L[ℂ] H} : Keeps (B.flat A) ↔ ∀ x ∈ P, A x ∈ P := by
  constructor
  · intro h x hx
    obtain ⟨f, rfl⟩ := B.E.surjective x
    rw [← B.flat_apply, B.cone]
    exact h f ((B.cone f).mp hx)
  · intro h f hf
    rw [← B.cone, B.flat_apply]
    exact h _ ((B.cone f).mpr hf)

/-- Multipliers commute with all restrictions. -/
theorem flat_cut (hD : D ≤ D.commutant) {u : H →L[ℂ] H} (hu : u ∈ D) (s hs) :
    Commute (B.flat u) (cut B.T.law s hs) := by
  have h : Commute u (B.E.conjStarAlgEquiv (cut B.T.law s hs)) :=
    VonNeumannAlgebra.mem_commutant_iff.mp (hD (B.cuts s hs)) u hu
  have := B.flat_commute.mpr h
  rwa [B.flat_back] at this

/-- An operator that commutes with the functions of the second side and with the second
reset commutes with the algebra of the second hole. -/
theorem far {Q : H →L[ℂ] H} (hc : ∀ s hs, Commute Q (B.E.conjStarAlgEquiv
    (cut B.T.law (sideB ⁻¹' s) (sideB_measurable hs)))) (hr : Commute Q (B.E.conjStarAlgEquiv B.right)) :
    Q ∈ (M Y).commutant := by
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun N hN => ?_
  have h := couple (D := B.T) B.resets_left B.resets_right (M := B.flat Q) (N := B.flat N)
    (fun F hF => by
      have := B.flat_commute.mpr (hc F hF)
      rwa [B.flat_back] at this)
    (by
      have := B.flat_commute.mpr hr
      rwa [B.flat_back] at this)
    (fun F hF => by
      have := B.flat_commute.mpr (show Commute N _ from
        VonNeumannAlgebra.mem_commutant_iff.mp (B.first F hF) N hN)
      rwa [B.flat_back] at this)
    (by
      have := B.flat_commute.mpr (show Commute N _ from
        VonNeumannAlgebra.mem_commutant_iff.mp B.left_far N hN)
      rwa [B.flat_back] at this)
  exact (B.flat_commute.mp h).symm

/-- The second reset on the space. -/
@[expose] noncomputable def reset : H →L[ℂ] H := B.E.conjStarAlgEquiv B.right

theorem reset_adjoint : B.reset.adjoint = B.reset := by
  refine B.E.conjStarAlgEquiv.symm.injective ?_
  change B.flat B.reset.adjoint = B.flat B.reset
  rw [← flat_adjoint, reset, B.flat_back, right_symmetric B.resets_right]

theorem reset_keeps {x : H} (hx : x ∈ P) : B.reset x ∈ P :=
  B.flat_keeps.mp (by rw [reset, B.flat_back]; exact right_keeps B.resets_right) x hx

private theorem sides : (inferInstance : MeasurableSpace (Code × Code × Code)) ≤
      .comap sideA inferInstance ⊔ .comap sideB inferInstance := sides_generate

include B in
/-- An operator of the first hole that keeps the cone after a change of sign commutes
with the algebra of the second hole, in its new form. -/
theorem turned (hD : D ≤ D.commutant) {u A : H →L[ℂ] H} (hu : u ∈ D) (hu₁ : u * u = 1) (hu₂ : u.adjoint = u)
    (hA : A ∈ M X) (hA₁ : A.adjoint = A) (hk : ∀ x ∈ P, (u * A * u) x ∈ P) : u * A * u ∈ (M Y).commutant := by
  obtain ⟨s, hs, he⟩ := sign_of_commute (u := B.flat u) (by rw [← flat_mul, hu₁, flat_one])
    (by rw [flat_adjoint, hu₂]) (B.flat_cut hD hu)
  have hc (F) (hF) : Commute (B.flat A) (cut B.T.law (sideB ⁻¹' F) (sideB_measurable hF)) := by
    have := B.flat_commute.mpr (show Commute A _ from
      VonNeumannAlgebra.mem_commutant_iff.mp (B.second F hF) A hA)
    rwa [B.flat_back] at this
  have hr : Commute (B.flat A) B.right := by
    have := B.flat_commute.mpr (show Commute A _ from VonNeumannAlgebra.mem_commutant_iff.mp B.right_far A hA)
    rwa [B.flat_back] at this
  have hf : B.flat (u * A * u) = sign s hs * B.flat A * sign s hs := by rw [flat_mul, flat_mul, he]
  have hq := Keeps.cross sides sideA_measurable sideB_measurable (right_keeps B.resets_right)
    (right_symmetric B.resets_right) (right_commute B.resets_right) hc hr
    (by rw [← hf]; exact B.flat_keeps.mpr hk) (by rw [flat_adjoint, hA₁])
  refine B.far (fun F hF => ?_) ?_
  · refine B.flat_commute.mp ?_
    rw [hf, B.flat_back, ← he]
    have h := B.flat_cut hD hu _ (sideB_measurable hF)
    exact (h.mul_left (hc F hF)).mul_left h
  · refine B.flat_commute.mp ?_
    rw [hf, B.flat_back]
    exact hq

end Board

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
