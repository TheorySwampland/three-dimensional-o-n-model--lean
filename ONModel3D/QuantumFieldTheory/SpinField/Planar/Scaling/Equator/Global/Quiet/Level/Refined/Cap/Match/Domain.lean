module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniformly bounded finite tests imply finiteness of the full
conditional information in every paired state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

open UniqueCFT.Entropy.PulseWord.Algebra (join join_mono Factor chargeAt_mono)
open Refined.Blend (Growth fee)
open Refined.Form (Triple Domain)
open scoped ENNReal

variable [TopologicalSpace.SeparableSpace H] {D A L X : VonNeumannAlgebra H} {m : ℕ}

theorem factor (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (g : Growth B Ω D A L C m) (hc : 0 ≤ C) (t : Triple D A L)
    (hi : join (join D A) L ≤ B) (hf : Factor X) (hl : X ≤ L) :
    Represents u v (fee D A X Ω) (162*(C+8)*Projection.budget (m+1)) := by
  have hg : Growth B Ω D A X C m := fun s hs Y hy hn hx =>
    (chargeAt_mono _ _ _ hl).trans (g s hs Y hy hn hx)
  have h₁ := Transfer.restrict t hf hl
  have h₂ := (join_mono le_rfl hl).trans hi
  exact extend u v (hg.affine hΩ h₁ h₂) hΩ (hg.polynomial hΩ hc h₂)
    (by positivity) (Transfer.stable hΩ h₁ hf h₂)

theorem domain (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (h : Pairs u v x a 1)
    (g : Growth B Ω D A L C m) (hc : 0 ≤ C) (t : Triple D A L)
    (hi : join (join D A) L ≤ B) : Domain D A L x Ω := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have hp := Transfer.admissible (h.square le_rfl le_rfl) hΩ hx (by positivity)
  let P := 162*(C+8)*Projection.budget (m+1)
  have hu : Transfer.Uniform D A L Ω x x (2*P*‖a‖+2*P*‖Ω‖) := by
    intro X hf hl
    obtain ⟨w,hw,he⟩ := factor u v hΩ g hc t hi hf hl
    have h₁ := Transfer.restrict t hf hl
    have hv : Pairs u v Ω Ω 1 := fun W hW => by
      rw [Complex.ofReal_one,one_mul]
      exact Quarter.vacuum_pair u v hW
    have hz (z : H) : |(⟪w,z⟫_ℂ).re| ≤ P*‖z‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))
    dsimp only
    rw [← Transfer.test_eq h₁ hf hx,← Transfer.test_eq h₁ hf hΩ,he x a hx h,he Ω Ω hΩ hv,abs_le]
    constructor <;> linarith only [abs_le.mp (hz a),abs_le.mp (hz Ω)]
  exact hu.domain (g.domain hΩ hi (Row.origin B Ω)) t hi hx hΩ hp hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
