module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Side
import UniqueCFT.Geometry.Wedge.Conjugate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign

/-! An involution of the space that exchanges the inside and the outside of the disks and
maps multipliers to multipliers is, up to a change of sign, an operator that keeps the
cone. The sign preserves the algebra of every disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Product (cut)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The open disk around the origin. -/
@[expose] noncomputable def disc (ρ : ℝ) : Set ℂ := Metric.ball 0 ρ

/-- The algebras of the disks are recovered from boards with one hole outside. -/
structure Round (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (P : Set H) : Prop where
  abelian : D ≤ D.commutant
  mono : ∀ ρ σ, 0 < ρ → ρ ≤ σ → M (disc ρ) ≤ M (disc σ)
  start : ∃ X Y, Nonempty (Board M D P X Y)
  inner : ∀ σ, 0 < σ → ∀ N : VonNeumannAlgebra H, (∀ ρ, 0 < ρ → ρ < σ → M (disc ρ) ≤ N) → M (disc σ) ≤ N
  cover : ∀ ρ σ, 0 < ρ → ρ < σ → ∀ Q, (∀ X Y, Nonempty (Board M D P X Y) → M (disc ρ) ≤ M X →
    Q ∈ (M Y).commutant) → Q ∈ M (disc σ)

/-- A real symmetric involution that exchanges the two sides of the circles. -/
structure Turns (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (P : Set H) (I : H →L[ℂ] H) : Prop where
  square : I * I = 1
  adjoint : I.adjoint = I
  mult : ∀ A ∈ D, I * A * I ∈ D
  real : ∀ x ∈ P, ∀ y ∈ P, (⟪x, I y⟫_ℂ).im = 0
  into : ∀ ρ, 0 < ρ → ∀ A ∈ M (disc ρ), I * A * I ∈ (M (disc ρ⁻¹)).commutant
  back : ∀ ρ, 0 < ρ → ∀ A ∈ (M (disc ρ)).commutant, I * A * I ∈ M (disc ρ⁻¹)

variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {I : H →L[ℂ] H}

private theorem exists_factor (R : Round M D P) (T : Turns M D P I) :
    ∃ u ∈ D, u * u = 1 ∧ u.adjoint = u ∧ Commute u I ∧ ∀ x ∈ P, (u * I) x ∈ P := by
  obtain ⟨X, Y, ⟨B⟩⟩ := R.start
  have hr : ∀ᵐ z ∂B.T.law, (B.flat I (one _) z).im = 0 := real_of_cut fun s hs => by
    rw [← B.E.inner_map_map, B.flat_apply]
    exact T.real _ ((B.cone _).mpr (cut_positive s hs _ one_positive)) _ ((B.cone _).mpr one_positive)
  obtain ⟨s, hs, hk, hc⟩ := exists_sign (I := B.flat I) (by rw [← B.flat_mul, T.square, B.flat_one])
    (by rw [B.flat_adjoint, T.adjoint]) hr fun s hs t ht => by
      have h := B.flat_cut R.abelian (T.mult _ (B.cuts s hs)) t ht
      rwa [B.flat_mul, B.flat_mul, B.flat_back] at h
  let u := B.E.conjStarAlgEquiv (sign s hs)
  have hu : B.flat u = sign s hs := B.flat_back _
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · change B.E.conjStarAlgEquiv (cut _ s hs - cut _ sᶜ hs.compl) ∈ D
    rw [map_sub]
    exact sub_mem (B.cuts s hs) (B.cuts _ _)
  · rw [← map_mul, sign_square, map_one]
  · refine B.E.conjStarAlgEquiv.symm.injective ?_
    change B.flat u.adjoint = B.flat u
    rw [← B.flat_adjoint, hu, sign_adjoint]
  · refine B.flat_commute.mp ?_
    rw [hu]
    exact hc
  · refine B.flat_keeps.mp ?_
    rw [B.flat_mul, hu]
    exact hk

theorem exists_turn (R : Round M D P) (T : Turns M D P I) :
    ∃ u ∈ D, u * u = 1 ∧ u.adjoint = u ∧ Commute u I ∧ (∀ x ∈ P, (u * I) x ∈ P) ∧
      ∀ ρ, 0 < ρ → ∀ A ∈ M (disc ρ), u * A * u ∈ M (disc ρ) := by
  obtain ⟨u, hu, h₁, h₂, h₃, h₄⟩ := exists_factor R T
  refine ⟨u, hu, h₁, h₂, h₃, h₄, ?_⟩
  have hm (A B : H →L[ℂ] H) : (A * B).adjoint = B.adjoint * A.adjoint := ContinuousLinearMap.adjoint_comp A B
  have anti {X : Set ℂ} {ρ : ℝ} (h : M (disc ρ) ≤ M X) {A : H →L[ℂ] H} (hA : A ∈ (M X).commutant) :
      A ∈ (M (disc ρ)).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg => VonNeumannAlgebra.mem_commutant_iff.mp hA g (h hg)
  -- The reset of an outer hole stays outside after the change of sign.
  have hreset {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ) {X Y : Set ℂ} (B : Board M D P X Y)
      (hX : M (disc ρ) ≤ M X) : u * B.reset * u ∈ (M (disc ρ')).commutant := by
    have h₀ : 0 < ρ := hρ'.trans hρ
    let A := I * B.reset * I
    have hA : A ∈ M (disc ρ⁻¹) := T.back ρ h₀ _ (anti hX B.right_far)
    have hA₁ : A.adjoint = A := by
      change (I * B.reset * I).adjoint = _
      rw [hm, hm, T.adjoint, B.reset_adjoint]
      exact (mul_assoc I B.reset I).symm
    have hk : ∀ x ∈ P, (u * A * u) x ∈ P := by
      have e : u * A * u = u * I * B.reset * (u * I) := by
        calc
          _ = u * I * B.reset * (I * u) := by change u * (I * B.reset * I) * u = _; simp only [mul_assoc]
          _ = _ := by rw [← h₃.eq]
      intro x hx
      rw [e]
      exact h₄ _ (B.reset_keeps (h₄ x hx))
    have hq : u * A * u ∈ M (disc ρ'⁻¹) := by
      refine R.cover ρ⁻¹ ρ'⁻¹ (inv_pos.mpr h₀) (inv_strictAnti₀ hρ' hρ) _ fun X' Y' ⟨B'⟩ hX' => ?_
      exact B'.turned R.abelian hu h₁ h₂ (hX' hA) hA₁ hk
    have h := T.into ρ'⁻¹ (inv_pos.mpr hρ') _ hq
    rw [inv_inv] at h
    have e : I * (u * A * u) * I = u * B.reset * u := by
      change I * (u * (I * B.reset * I) * u) * I = _
      calc
        _ = I * u * I * B.reset * (I * (u * I)) := by simp only [mul_assoc]
        _ = _ := by rw [h₃.eq, ← mul_assoc I I u, T.square, one_mul, ← h₃.eq, mul_assoc u I I, T.square, mul_one]
    rwa [e] at h
  have hstep {ρ' σ : ℝ} (hρ' : 0 < ρ') (hσ : ρ' < σ) {A : H →L[ℂ] H} (hA : A ∈ M (disc ρ')) :
      u * A * u ∈ M (disc σ) := by
    obtain ⟨ρ, h₅, h₆⟩ := exists_between hσ
    refine R.cover ρ σ (hρ'.trans h₅) h₆ _ fun X Y ⟨B⟩ hX => B.far (fun s hs => ?_) ?_
    · have hp : Commute u (B.E.conjStarAlgEquiv (cut B.T.law (sideB ⁻¹' s) (sideB_measurable hs))) :=
        VonNeumannAlgebra.mem_commutant_iff.mp (R.abelian (B.cuts _ _)) u hu
      have hq : Commute A (B.E.conjStarAlgEquiv (cut B.T.law (sideB ⁻¹' s) (sideB_measurable hs))) :=
        VonNeumannAlgebra.mem_commutant_iff.mp (B.second s hs) A (hX (R.mono ρ' ρ hρ' h₅.le hA))
      exact (hp.mul_left hq).mul_left hp
    · have h : A * (u * B.reset * u) = u * B.reset * u * A :=
        VonNeumannAlgebra.mem_commutant_iff.mp (hreset hρ' h₅ B hX) A hA
      change u * A * u * B.reset = B.reset * (u * A * u)
      calc
        _ = u * (A * (u * B.reset * u)) * u := by simp only [mul_assoc, h₁, mul_one]
        _ = u * u * B.reset * (u * A * u) := by rw [h]; simp only [mul_assoc]
        _ = _ := by rw [h₁, one_mul]
  intro ρ hρ A hA
  let w : UniqueCFT.Geometry.Wedge.Motion H := Unitary.linearIsometryEquiv ⟨u, by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, h₂]
    exact ⟨h₁, h₁⟩⟩
  have hw (A : H →L[ℂ] H) : w.conjStarAlgEquiv.symm A = u * A * u := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (star u) (A (u x)) = u (A (u x))
    rw [ContinuousLinearMap.star_eq_adjoint, h₂]
  have hN := R.inner ρ hρ (UniqueCFT.Geometry.Wedge.conjugate w (M (disc ρ))) fun ρ' h₅ h₆ A hA => by
    rw [UniqueCFT.Geometry.Wedge.mem_conjugate, hw]
    exact hstep h₅ h₆ hA
  have h := UniqueCFT.Geometry.Wedge.mem_conjugate.mp (hN hA)
  rwa [hw] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
