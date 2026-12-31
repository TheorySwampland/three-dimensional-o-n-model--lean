module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Moment
import UniqueCFT.Analysis.Modular.Complement
import UniqueCFT.Analysis.Modular.Invariant
import Mathlib.Tactic.Linarith

/-! Pair the two modular quarter powers on opposite sides of
a standard algebra. Their product reproduces the vacuum matrix
element on the unshifted line. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Complex UniqueCFT.Modular Quarter
open scoped Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {A B : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem backwards {U V : ℝ → H → H} {s : ℝ}
    (h : Reach U x y s) (e : ∀ t z, U (-t) z = V t z) : Reach V y x s := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,h₀,h₁⟩ := h
  let p (z : ℂ) := -z + s*I
  have hp : Differentiable ℂ p := differentiable_id.neg.add_const _
  have he (z : ℂ) : (p z).im = -z.im+s := by simp [p]
  have hi (z : ℂ) (h : 0 ≤ z.im ∧ z.im ≤ s) : 0 ≤ (p z).im ∧ (p z).im ≤ s := by
    rw [he]
    constructor <;> linarith only [h.1,h.2]
  refine ⟨F ∘ p,hd.comp hp.differentiableOn ?_,hc.comp hp.continuous.continuousOn hi,
    ⟨C,fun z hz ht => hC _ (hi z ⟨hz,ht⟩).1 (hi z ⟨hz,ht⟩).2⟩,?_,?_⟩
  · intro z hz
    change 0 < z.im ∧ z.im < s at hz
    change 0 < (p z).im ∧ (p z).im < s
    rw [he]
    constructor <;> linarith only [hz.1,hz.2]
  · intro t
    simpa [p] using (h₁ (-t)).trans (e t y)
  intro t
  simpa [p,neg_add_rev,add_assoc,add_comm,add_left_comm] using (h₀ (-t)).trans (e t x)

theorem reaches (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (ha : A ∈ M) :
    Reach (fun t => unitary (standard h h') t) (star A Ω) (test h h' A (π/2)) (π/2) := by
  have he := along_reach (local_graph h h' (star_mem ha))
    (le_refl 0) (half_pos Real.pi_pos) (by linarith only [Real.pi_pos])
  rwa [along_zero (local_graph h h' (star_mem ha)),zero_add] at he

theorem opposite (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (h'' : Cyclic M.commutant.commutant Ω) (ha : A ∈ M) (hb : B ∈ M.commutant) :
    ⟪test h h' A (π/2),test h' h'' B (π/2)⟫_ℂ = ⟪star A Ω,star B Ω⟫_ℂ := by
  refine Reach.symmetric (U := fun t => (unitary (standard h h') t).toLinearIsometry)
    (half_pos Real.pi_pos) (reaches h h' ha) (backwards (reaches h' h'' hb) ?_)
  intro t z
  change motion (standard h' h'') (-t) z = motion (standard h h') t z
  rw [standard_commutant h h' h'',motion_complement,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
