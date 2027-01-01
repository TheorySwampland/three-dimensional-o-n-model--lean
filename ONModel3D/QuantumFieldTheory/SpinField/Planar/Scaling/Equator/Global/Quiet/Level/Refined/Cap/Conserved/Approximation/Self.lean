module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Approximation.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Approximation.Extension
import Mathlib.Tactic.Positivity

/-! Project the representing vector into the local real subspace. The commuting self-adjoint test sees exactly a real scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation

open Real UniqueCFT.Modular
open Refined.Blend (Affine Polynomial loss loss_pos)
open Cap.Local (response)
open Cap.Row (self line)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x : H} {Y : H →L[ℂ] H} {P s : ℝ} {F : H → ℝ} {m : ℕ}

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal


theorem real_inner (hx : x ∈ localSpace M Ω) (hy : Y ∈ M.commutant) (hs : star Y = Y) :
    ⟪x,Y Ω⟫_ℂ = (⟪x,Y Ω⟫_ℝ : ℂ) := by
  have he := ClosedSubmodule.mem_symplComp_iff.mp
    (commutant_le M Ω (selfAdjoint_mem hy hs Ω)) x hx
  exact Complex.ext rfl he

theorem self_adjoint (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (hF : Affine M Ω F) (hΩ : ‖Ω‖ = 1) (hP : Polynomial M Ω F P m)
    (h₁ : 0 ≤ P) (hs : 1 ≤ s) :
    let D := 162*P*loss s m
    ∃ x ∈ (standard u v).toClosedSubmodule, ‖x‖ ≤ D ∧
      ∀ Y ∈ M.commutant, star Y = Y →
        ‖⟪x,Y Ω⟫_ℂ - (response F Ω (Y Ω) : ℂ)‖ ≤ D * exp (-s) * ‖Y‖ := by
  have hl := loss_pos hs m
  obtain ⟨w,hw,he⟩ := represent (project M Ω) (line hF) (by positivity : 0 ≤ 162*P*loss s m)
    (exp_pos (-s)).le (estimate hF hΩ hP h₁ hs)
  let K := space M Ω
  have hx : K.starProjection w ∈ localSpace M Ω := K.starProjection_apply_mem w
  refine ⟨_,hx,(K.norm_starProjection_apply_le w).trans hw,fun Y hy hY => ?_⟩
  rw [real_inner hx hy hY,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    K.inner_starProjection_left_eq_right]
  exact he ⟨Y,hy,hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Approximation
end
