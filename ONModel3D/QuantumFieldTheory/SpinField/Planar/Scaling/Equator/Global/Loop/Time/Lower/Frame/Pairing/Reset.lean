module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Ring

/-! Two-hole charts with the two positive resets. Identities between the algebras of
the control windows pass to the resets through arbitrary bounded multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Code multiplier multiplier_ae)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : FieldLaw 2}

/-- A two-hole chart for X and Y together with resets controlled by the windows X' and Y'.
Every exchange of the two window algebras between bounded multipliers holds
for the two resets as well. -/
structure Resetting (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (j : space μ →ₗᵢ[ℂ] H) (X Y X' Y' : Set ℂ) extends Pairing Ω M D j X Y where
  T : Planar.Recovery.Plane.Arm.Product.Reset.Table Code Code Code
  base : T.ρ = q.base
  slot_first : T.μ = q.slot 0
  slot_second : T.ν = q.slot 1
  left : Lp ℂ 2 T.law →L[ℂ] Lp ℂ 2 T.law
  right : Lp ℂ 2 T.law →L[ℂ] Lp ℂ 2 T.law
  acts_left : T.Acts left T.left
  acts_right : T.Acts right T.right
  clause : ∀ (m : Fin 6 → Code × (Fin 2 → Code) → ℂ) (hm : ∀ i, Measurable (m i))
    (hb : ∀ i, ∃ C : ℝ, ∀ z, ‖m i z‖ ≤ C),
    let L := fun i => e.U.conjStarAlgEquiv (multiplier q.law (m i) (hm i) (hb i))
    let E := (twoSlots q T base slot_first slot_second).trans e.U
    (∀ A ∈ M X', ∀ B ∈ M Y', L 0 * A * L 1 * B * L 2 = L 3 * B * L 4 * A * L 5) →
      L 0 * E.conjStarAlgEquiv left * L 1 * E.conjStarAlgEquiv right * L 2 =
        L 3 * E.conjStarAlgEquiv right * L 4 * E.conjStarAlgEquiv left * L 5

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H} {X Y X' Y' : Set ℂ}

private theorem rotate_conjugate (P : Resetting Ω M D j X Y X' Y')
    (F : Code × (Fin 2 → Code) → Circle) (hF : Measurable F) (A : H →L[ℂ] H) :
    (rotate P.e.U F hF).conjStarAlgEquiv A =
      P.e.U.conjStarAlgEquiv (multiplier P.q.law (fun z => (F z : ℂ)) (Circle.measurable_coe.comp hF)
          ⟨1,fun _ => by simp⟩) * A *
        P.e.U.conjStarAlgEquiv (multiplier P.q.law (fun z => ((F z)⁻¹ : Circle))
          (Circle.measurable_coe.comp hF.inv) ⟨1,fun _ => by simp⟩) := by
  have h₁ := rotate_conj P.e.U F hF
  have h₂ := rotate_conj P.e.U (fun z => (F z)⁻¹) hF.inv
  rw [← h₁,← h₂,rotate_inv P.e.U F hF]
  exact ContinuousLinearMap.ext fun _ => rfl

private theorem multiplier_one {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) :
    multiplier ν (fun _ => (1:ℂ)) measurable_const ⟨1,fun _ => by simp⟩ = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [multiplier_ae ν (fun _ => (1:ℂ)) measurable_const ⟨1,fun _ => by simp⟩ x] with z hz
  rw [hz,one_mul]
  rfl

/-- A phase preserving commutation of the control windows preserves commutation of the resets. -/
theorem Resetting.compatible (P : Resetting Ω M D j X Y X' Y')
    (F : Code × (Fin 2 → Code) → Circle) (hF : Measurable F)
    (h : ∀ A ∈ M X', ∀ B ∈ M Y', Commute ((rotate P.e.U F hF).conjStarAlgEquiv A) B) :
    let E := (twoSlots P.q P.T P.base P.slot_first P.slot_second).trans P.e.U
    Commute ((rotate P.e.U F hF).conjStarAlgEquiv (E.conjStarAlgEquiv P.left))
      (E.conjStarAlgEquiv P.right) := by
  intro E
  let f (z : Code × (Fin 2 → Code)) : ℂ := F z
  let g (z : Code × (Fin 2 → Code)) : ℂ := ((F z)⁻¹ : Circle)
  let u (_ : Code × (Fin 2 → Code)) : ℂ := 1
  have hf : Measurable f := Circle.measurable_coe.comp hF
  have hg : Measurable g := Circle.measurable_coe.comp hF.inv
  have hu : Measurable u := measurable_const
  let m : Fin 6 → Code × (Fin 2 → Code) → ℂ := ![f,g,u,u,f,g]
  have hm : ∀ i, Measurable (m i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hu
    · exact hu
    · exact hf
    · exact hg
  have hb : ∀ i, ∃ C : ℝ, ∀ z, ‖m i z‖ ≤ C := by
    intro i
    refine ⟨1,fun z => ?_⟩
    fin_cases i <;> simp [m,f,g,u]
  have hone : P.e.U.conjStarAlgEquiv (multiplier P.q.law u hu ⟨1,fun _ => by simp [u]⟩) = 1 := by
    rw [show multiplier P.q.law u hu ⟨1,fun _ => by simp [u]⟩ = 1 from multiplier_one _,map_one]
  have hc := P.clause m hm hb (fun A hA B hB => by
    have hab := (h A hA B hB).eq
    rw [rotate_conjugate] at hab
    change P.e.U.conjStarAlgEquiv (multiplier P.q.law f hf _) * A *
        P.e.U.conjStarAlgEquiv (multiplier P.q.law g hg _) * B *
          P.e.U.conjStarAlgEquiv (multiplier P.q.law u hu _) =
      P.e.U.conjStarAlgEquiv (multiplier P.q.law u hu _) * B *
        P.e.U.conjStarAlgEquiv (multiplier P.q.law f hf _) * A *
          P.e.U.conjStarAlgEquiv (multiplier P.q.law g hg _)
    rw [hone,mul_one,one_mul]
    simpa only [mul_assoc] using hab)
  change _ * _ = _ * _
  rw [rotate_conjugate]
  change P.e.U.conjStarAlgEquiv (multiplier P.q.law f hf _) * E.conjStarAlgEquiv P.left *
        P.e.U.conjStarAlgEquiv (multiplier P.q.law g hg _) * E.conjStarAlgEquiv P.right *
          P.e.U.conjStarAlgEquiv (multiplier P.q.law u hu _) =
      P.e.U.conjStarAlgEquiv (multiplier P.q.law u hu _) * E.conjStarAlgEquiv P.right *
        P.e.U.conjStarAlgEquiv (multiplier P.q.law f hf _) * E.conjStarAlgEquiv P.left *
          P.e.U.conjStarAlgEquiv (multiplier P.q.law g hg _) at hc
  rw [hone,mul_one,one_mul] at hc
  simpa only [mul_assoc] using hc

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
