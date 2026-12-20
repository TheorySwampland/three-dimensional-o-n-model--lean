module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.LocalProduct

/-! Spin localization first averages over all phases, then restricts each
transverse projection to a chord. Both tests share the entire product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Multi StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {V : Type}

def chordSpin (h : i ≠ j) (c : Chord (Transverse i j)) (z : Rotor) : Spin N :=
  joinSpin h (c.point z.1,z.2)

def alongSpin (h : i ≠ j) (c : V → Chord (Transverse i j)) (ω : V → Rotor) : V → Spin N :=
  fun v => chordSpin h (c v) (ω v)

theorem continuous_chordSpin (h : i ≠ j) (c : Chord (Transverse i j)) :
    Continuous (chordSpin h c) :=
  (continuous_joinSpin h).comp ((c.continuous_point.comp continuous_fst).prodMk continuous_snd)

theorem continuous_alongSpin (h : i ≠ j) (c : V → Chord (Transverse i j)) :
    Continuous (alongSpin h c) :=
  continuous_pi fun v => (continuous_chordSpin h (c v)).comp (continuous_apply v)

theorem point_radius (c : Chord (Transverse i j)) (u : unitInterval) :
    discRadius (c.point u) = c.radius * 2 * Real.sqrt u.val * Real.sqrt (1-u.val) := by
  have hr := c.radius_pos
  apply (sq_eq_sq₀ (discRadius_nonneg _) (by positivity)).mp
  rw [discRadius_sq]
  change 1 - ‖c.param u.val‖ ^ 2 = _
  rw [c.norm_param_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt u.property.1,
    Real.sq_sqrt (sub_nonneg.mpr u.property.2)]
  ring

theorem coord_chordSpin (h : i ≠ j) (c : Chord (Transverse i j)) (z : Rotor) :
    coord i j (chordSpin h c z) = (c.radius : ℂ) * complexSpin z := by
  rw [chordSpin,coord_joinSpin,point_radius,complexSpin]
  push_cast
  ring

theorem proj_chordSpin (h : i ≠ j) (c : Chord (Transverse i j)) (z : Rotor) :
    (spinProj i j (chordSpin h c z)).val = c.base + (c.radius * axis z) • c.axis := by
  rw [chordSpin,spinProj_joinSpin]
  rfl

variable [Fintype V] {F G : (V → Spin N) → ℝ}

def phaseAverage (h : i ≠ j) (F : (V → Spin N) → ℝ) (u : V → Disc i j) : ℝ :=
  ∫ z, F (joined V h (u,z)) ∂XY.product V

theorem continuous_phaseAverage (h : i ≠ j) (hF : Continuous F) :
    Continuous (phaseAverage h F) := by
  unfold phaseAverage
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.product V)
      (f := fun u z => F (joined V h (u,z))) (hF.comp (continuous_joined V h)) isCompact_univ

theorem localize_spin [Nontrivial (Transverse i j)] (h : i ≠ j) (hF : Continuous F)
    (hG : Continuous G) (hp : 0 < ∫ x, F x ∂spinProduct N V)
    (hq : 0 < ∫ x, G x ∂spinProduct N V) :
    ∃ (c : V → Chord (Transverse i j)) (w : V → Profile),
      (0 < ∫ ω, F (alongSpin h c ω) ∂productLaw w) ∧
      (0 < ∫ ω, G (alongSpin h c ω) ∂productLaw w) := by
  rw [integral_joined V h hF] at hp
  rw [integral_joined V h hG] at hq
  obtain ⟨c,w,h₁,h₂⟩ := localize_product (continuous_phaseAverage h hF)
    (continuous_phaseAverage h hG) hp hq
  refine ⟨c,w,?_,?_⟩
  · rw [integral_angles w (F := fun ω => F (alongSpin h c ω))
      (hF.comp (continuous_alongSpin h c))]
    exact h₁
  · rw [integral_angles w (F := fun ω => G (alongSpin h c ω))
      (hG.comp (continuous_alongSpin h c))]
    exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
