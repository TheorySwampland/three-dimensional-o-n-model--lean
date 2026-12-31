module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Space
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Linarith

/-! The unit ball paired with a quarter vector detects exactly
the mixed vacuum readings on the opposite algebra. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open UniqueCFT.Modular Quarter
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {B : H →L[ℂ] H}
    (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)

theorem upper (X : self M) :
    Reach (fun t => unitary (standard h h') t) (quarter h h' X)
      (polar (standard h h') (X.val Ω)) (π/2) := by
  have he := local_graph h h' X.property.1
  rw [X.property.2] at he
  have ht := half_pos Real.pi_pos
  have hu := along_reach he ht.le ht (add_halves _).le
  rw [add_halves,along_top he] at hu
  change Reach _ (along (standard h h') (star X.val Ω) (π/2)) _ _
  rwa [X.property.2]

theorem quarter_inner (X Y : self M) :
    ⟪quarter h h' X,quarter h h' Y⟫_ℂ = ⟪X.val Ω,polar (standard h h') (Y.val Ω)⟫_ℂ :=
  Reach.symmetric (U := fun t => (unitary (standard h h') t).toLinearIsometry)
    (half_pos Real.pi_pos) (quarter_reach h h' X) (upper h h' Y)

theorem paired (hB : B ∈ M.commutant) (hs : star B = B) :
    ∃ Y : self M, ‖Y‖ ≤ ‖B‖ ∧ ∀ X : self M,
      ⟪quarter h h' X,quarter h h' Y⟫_ℂ = expect Ω (X.val * B) := by
  let J := modularConjugation (standard h h')
  have hu : J.push B ∈ M := by
    have hh : B ∈ J.image M := (conjugation_image h h').symm ▸ hB
    exact J.mem_image.mp hh
  have hv : star (J.push B) = J.push B := by rw [← J.push_star,hs]
  refine ⟨⟨_,hu,hv⟩,J.push_norm_le _,fun X => ?_⟩
  rw [quarter_inner,expect_apply,mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,X.property.2]
  change ⟪X.val Ω,J.act (J.push B Ω)⟫_ℂ = _
  rw [J.push_apply,J.twice,show J.act Ω = Ω from modularConjugation_vacuum h h']

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem real_part (Y : self M) {b : ℝ}
    (hY : ∀ Z : self M, ‖Z‖ ≤ 1 → ⟪quarter h h' Z,quarter h h' Y⟫_ℝ ≤ b)
    (hB : B ∈ M.commutant) (hs : star B = B) (hn : ‖B‖ ≤ 1) :
    (expect Ω (Y.val * B)).re ≤ b := by
  obtain ⟨Z,hz,he⟩ := paired h h' hB hs
  have hh := hY Z (hz.trans hn)
  rw [real_inner_comm,real_inner_eq_re_inner ℂ,he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
