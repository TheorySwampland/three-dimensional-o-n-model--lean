module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Testing a conditional charge against a real primary. Its bounded
exterior approximation uses the vacuum bound. The error is paid by the
same quarter vector which represents the conditional charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}

open UniqueCFT.Modular (Cyclic)

variable {u : Cyclic M Ω} {v : Cyclic M.commutant Ω} {z w : H}

theorem test (hΩ : ‖Ω‖ = 1) (hi : join (join D A) B ≤ M)
    (h : Affine M Ω (fee D A B Ω)) (h₀ : 0 < δ) (hd : δ ≤ 1)
    (hq : chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (C * δ^2)) (hc : 0 ≤ C)
    (hw : Reads u v (fee D A B Ω) w)
    (Y : Row.self M.commutant) (he : expect Ω Y.val = 0) :
    |(⟪w,z⟫_ℂ).re| ≤ (C+2)*δ*‖Y‖ + ‖w‖ * ‖Row.opposite u v Y - z‖ := by
  have ht := centered hΩ hi h h₀ hd hq hc Y he
  change |response _ Ω (Y.val Ω)| ≤ _ at ht
  rw [hw Y] at ht
  have hx := (Complex.abs_re_le_norm ⟪w,Row.opposite u v Y - z⟫_ℂ).trans (norm_inner_le_norm ..)
  rw [inner_sub_right,Complex.sub_re] at hx
  rw [abs_le] at ht hx ⊢
  constructor <;> linarith only [ht.1,ht.2,hx.1,hx.2]

theorem project [TopologicalSpace.SeparableSpace H] {m N : ℕ} {K d T : ℝ}
    (hΩ : ‖Ω‖ = 1) (hi : join (join D A) B ≤ M)
    (g : Growth M Ω D A B P m) (h : Form.Triple D A B)
    (h₀ : 0 < δ) (hd : δ ≤ 1)
    (hq : chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (C * δ^2)) (hc : 0 ≤ C)
    (hw : Reads u v (fee D A B Ω) w) (hr : ‖w‖ ≤ 162*(P+8)*Projection.budget (m+1))
    (hT : 2 ≤ T)
    (ha : ∀ R : ℝ, 2 ≤ R → ∃ Y : Row.self M.commutant,
      expect Ω Y.val = 0 ∧ ‖Y‖ ≤ K * R^d ∧ ‖Row.opposite u v Y - z‖ ≤ K * R^(d-(N:ℝ))) :
    |(⟪w,z⟫_ℂ).re| ≤ (C+2)*δ*(K*T^d) +
      162*(P+8)*Projection.budget (m+1)*(K*T^(d-(N:ℝ))) := by
  obtain ⟨Y,he,hn,hh⟩ := ha T hT
  refine (test hΩ hi (g.affine hΩ h hi) h₀ hd hq hc hw Y he).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hn (by positivity))
    (mul_le_mul hr hh (norm_nonneg _) ((norm_nonneg _).trans hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
