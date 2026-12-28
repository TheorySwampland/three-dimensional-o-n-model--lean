module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extension

/-! The total rigid derivative tested against two noisy reports is the
physical two-window translation. The unmarked positions may move
arbitrarily and the ordinary table may vary with the probe positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh


variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : Point 2} {u : Test} {h c : ℝ}

def motion (u : Test) : Chain.Jet := Flux.rigid (Flux.field (velocity u.stream))

theorem motion_left (hx : x ∈ tsupport ⇑u.left) :
    motion u x = Chain.translation (u.speed • Pi.single 0 1) := by
  have hf : Flux.Flat (Flux.field (velocity u.stream)) x 0 (Pi.single 0 u.speed) := by
    intro p hp
    have he := sub_eq_zero.mp (norm_le_zero_iff.mp hp)
    subst p
    exact (u.inner x hx).mono fun _ he => funext he
  rw [motion, hf.jet x (by simp)]
  congr 1
  ext i
  by_cases hi : i = 0 <;> simp [hi]

theorem motion_right (hy : y ∈ tsupport ⇑u.right) : motion u y = 0 := by
  have hf : Flux.Flat (Flux.field (velocity u.stream)) y 0 0 := by
    intro p hp
    have he := sub_eq_zero.mp (norm_le_zero_iff.mp hp)
    subst p
    exact (u.outer y hy).mono fun _ he => funext he
  rw [motion, hf.jet y (by simp)]
  rfl

variable [Fintype I]

open Chain.Detector (joint)

abbrev leftLabel (I : Type) : (I ⊕ Fin 2) × Fin 2 := (.inr 0, 0)
abbrev rightLabel (I : Type) : (I ⊕ Fin 2) × Fin 2 := (.inr 1, 0)

def marked (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Grid.Table (I ⊕ Fin 2)) (u : Test) :
    SpinConfiguration 2 × ((I ⊕ Fin 2) × Fin 2 → ℝ) → ℝ :=
  Chain.Detector.marked T.pos (motion u) ν T.signal T.velocity (leftLabel I) (rightLabel I)

theorem marked_integral {T : Grid.Table I} (hT : FiniteMoment ν T)
    (z : Spacing → Spacing) (b : Spacing) (h c : ℝ)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right) :
    let F := marked ν (extend T z b h c x y) u
    Integrable F (joint ν (I ⊕ Fin 2)).toMeasure ∧
      (∫ p, F p ∂(joint ν (I ⊕ Fin 2)).toMeasure) =
        c ^ 2 * variation ν z b u h x y := by
  let U := extend T z b h c x y
  have hU := hT.extend z b h c x y
  have hl : motion u (U.pos (leftLabel I).1) = Chain.translation (u.speed • Pi.single 0 1) :=
    motion_left hx
  have hr : motion u (U.pos (rightLabel I).1) = 0 := motion_right hy
  have he := Chain.Detector.position_translation U.pos (motion u) hU.signal hU.velocity
    (leftLabel I) (rightLabel I) hl hr
  refine ⟨he.1, he.2.trans ?_⟩
  have heq (σ : SpinConfiguration 2) :
      U.velocity (leftLabel I).1 (0,0) (leftLabel I).2 σ * U.signal (rightLabel I) σ =
      c^2 * (speed z b h 0 x σ * signal z b h y σ) := by
    change c * speed z b h 0 x σ * (c * signal z b h y σ) = _
    ring
  change u.speed * (∫ σ, U.velocity (leftLabel I).1 (0,0) (leftLabel I).2 σ *
    U.signal (rightLabel I) σ ∂ν.toMeasure) = _
  simp_rw [heq]
  rw [integral_const_mul, variation, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
