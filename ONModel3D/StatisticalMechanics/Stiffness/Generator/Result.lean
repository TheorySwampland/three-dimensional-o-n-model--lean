module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Combine
public import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase

/-! The full response of a phase magnetized along a coordinate axis, from one
rotation of the axis and the rotations that fix it. A phase is determined by
its mean, so it has every symmetry of the mean. At zero magnetization this is
the full rotation group, and one vanishing coefficient suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram Generator
open scoped InnerProductSpace

variable {N : ℕ+} {β ρ m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

namespace Generator

/-- Exchange two coordinates. -/
def exchange (p q : Fin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap p q)

theorem exchange_axis (p q a : Fin N) : exchange p q (axis a) = axis (Equiv.swap p q a) :=
  LinearIsometryEquiv.piLpCongrLeft_single _ _ _

theorem conjugate_exchange (p q a b : Fin N) :
    conjugate (exchange p q) (basicRotation a b) =
      basicRotation (Equiv.swap p q a) (Equiv.swap p q b) := by
  ext1 v
  rw [conjugate_basicRotation, exchange_axis, exchange_axis, basicRotation_apply]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]

theorem response_exchange {p q a b : Fin N} {r : ℝ} (hν : rotateLaw (exchange p q) ν = ν)
    (h : HasResponse β ν (basicRotation a b) (basicRotation a b) r) :
    HasResponse β ν (basicRotation (Equiv.swap p q a) (Equiv.swap p q b))
      (basicRotation (Equiv.swap p q a) (Equiv.swap p q b)) r := by
  simpa only [hν, conjugate_exchange] using (response_rotate (exchange p q)).mp h

/-- One rotation of the axis determines all of them. -/
theorem response_transverse {e q : Fin N} (hq : q ≠ e)
    (hν : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U (axis e) = axis e → rotateLaw U ν = ν)
    (h : HasResponse β ν (basicRotation e q) (basicRotation e q) ρ) (p : Fin N) (hp : p ≠ e) :
    HasResponse β ν (basicRotation e p) (basicRotation e p) ρ := by
  have hs : Equiv.swap q p e = e := Equiv.swap_apply_of_ne_of_ne hq.symm hp.symm
  have hu := hν (exchange q p) (by rw [exchange_axis, hs])
  simpa only [hs, Equiv.swap_apply_left] using response_exchange hu h

end Generator

/-- Invariance of a phase under the stabilizer of a direction of its mean. -/
theorem IsPhase.rotate_eq (hν : IsPhase β ν) (hβ : 0 < β) {v : SpinSpace N}
    (hm : magnetization ν = m • v) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hU : U v = v) :
    rotateLaw U ν = ν :=
  stabilizer_of_maximal hβ hν.stationary hν.gibbs hν.length U (by rw [hm, map_smul, hU])

/-- At zero magnetization every rotation preserves the phase. -/
theorem IsPhase.rotate_eq_of_zero (hν : IsPhase β ν) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    rotateLaw U ν = ν :=
  hν.rotate_eq (m := 0) (v := 0) hβ (by
    rw [smul_zero, ← norm_eq_zero, hν.length, hz]) U (map_zero U)

/-- The response of every pair of skew generators. In one component there is
no transverse axis and all skew generators vanish. -/
theorem IsPhase.response_axis (hν : IsPhase β ν) (hβ : 0 < β) {e : Fin N}
    (hm : magnetization ν = m • EuclideanSpace.single e 1)
    (h : ∀ q, q ≠ e → HasResponse β ν (basicRotation e q) (basicRotation e q) ρ)
    (h₀ : ∀ p q, p ≠ e → q ≠ e → p ≠ q →
      HasResponse β ν (basicRotation p q) (basicRotation p q) 0)
    (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
    HasResponse β ν T S
      (ρ * ⟪T (EuclideanSpace.single e 1), S (EuclideanSpace.single e 1)⟫_ℝ) :=
  response_combine (hν.rotate_eq hβ hm) h h₀ hT hS

/-- One transverse coordinate suffices for the coefficient `ρ`. -/
theorem IsPhase.response_one (hν : IsPhase β ν) (hβ : 0 < β) {e q : Fin N}
    (hm : magnetization ν = m • EuclideanSpace.single e 1) (hq : q ≠ e)
    (h : HasResponse β ν (basicRotation e q) (basicRotation e q) ρ)
    (h₀ : ∀ p q, p ≠ e → q ≠ e → p ≠ q →
      HasResponse β ν (basicRotation p q) (basicRotation p q) 0)
    (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
    HasResponse β ν T S
      (ρ * ⟪T (EuclideanSpace.single e 1), S (EuclideanSpace.single e 1)⟫_ℝ) :=
  hν.response_axis hβ hm (response_transverse hq (hν.rotate_eq hβ hm) h) h₀ hT hS

/-- At zero magnetization one vanishing diagonal response gives all of them. -/
theorem IsPhase.response_zero (hν : IsPhase β ν) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) {p q : Fin N} (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) 0)
    (hT : T.adjoint = -T) (hS : S.adjoint = -S) : HasResponse β ν T S 0 := by
  have hu := hν.rotate_eq_of_zero hβ hz
  have hp (b : Fin N) (hb : b ≠ p) : HasResponse β ν (basicRotation p b) (basicRotation p b) 0 :=
    response_transverse hpq.symm (fun U _ => hu U) h b hb
  have hs := response_combine (e := p) (fun U _ => hu U) hp (fun a b ha _ hab => by
    have ht := response_exchange (hu (exchange p a)) (hp (Equiv.swap p a b) ?_)
    · simpa only [Equiv.swap_apply_left, Equiv.swap_apply_self] using ht
    · intro he
      exact hab ((Equiv.swap_apply_eq_iff.mp he).trans (Equiv.swap_apply_left p a)).symm) hT hS
  simpa only [zero_mul] using hs

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
