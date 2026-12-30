module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.Linarith

/-! The radial contraction of a stage gives a fiber with regular heat. The magnetic
projection is the projection onto the closed multiplier orbit of the vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Exclusion.Detection.Mixing (RegularHeat)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

/-- The radial contraction by the factor exp (-1). -/
@[expose] def unitRadial (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) : H →L[ℂ] H :=
  radial J l p (Real.exp (-1))

theorem unit_mem : Real.exp (-1) ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _, by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)⟩

theorem Stage.heated (S : Stage M D P Ω J C l p) (g : Geometric D J C l) (hD : D.commutant = D) (hP : IsClosed P)
    (hp : ∀ a, 0 ≤ a → p a Ω = Ω) (hc : IsCompactOperator (unitRadial J l p)) {N : Submodule ℂ H}
    [N.HasOrthogonalProjection] (hN : closure (range fun A : D => A.val Ω) = N) :
    Heated M D P C (unitRadial J l p) N.starProjection := by
  have hr : Real.exp (-1) ∈ Ioc (0:ℝ) 1 := ⟨unit_mem.1, unit_mem.2.le⟩
  have ha : (unitRadial J l p).adjoint = unitRadial J l p := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    exact fun x y => (S.heats.radial_symmetric hr x y).symm
  have hk : ∀ x ∈ P, unitRadial J l p x ∈ P := fun x hx => S.radial_keeps g hr hx
  have hΩ : unitRadial J l p Ω = Ω := by
    have hq : 0 ≤ (1 - Real.exp (-1)) / (1 + Real.exp (-1)) :=
      div_nonneg (by linarith [hr.2]) (by linarith [hr.1])
    rw [unitRadial, radial_apply, hp _ hq, S.fixed]
    change J.act (p _ (J.act Ω)) = Ω
    rw [S.fixed_flip, hp _ hq, S.fixed_flip]
  obtain ⟨X, Y, ⟨B⟩⟩ := S.round.start
  obtain ⟨h₁, h₂⟩ := orbit_projection B hD hk ha S.vacuum hΩ hN
  exact {
    board := S.round.start
    masa := hD
    closed := hP
    real := S.real
    keeps := hk
    adjoint := ha
    compact := hc
    pos := fun x hx => S.heats.radial_positive hr hx
    mem := h₁
    idem := N.isIdempotentElem_starProjection
    symmetric := isSelfAdjoint_starProjection N
    commute := h₂ }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
