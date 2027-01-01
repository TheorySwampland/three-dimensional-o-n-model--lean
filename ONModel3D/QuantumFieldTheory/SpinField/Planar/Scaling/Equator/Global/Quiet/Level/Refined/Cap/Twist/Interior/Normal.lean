module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Budget
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-! The normal vector at a nearest point bounds all short-time matrix entries via a singleton of the admissible budget with matched phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior

open Set
open scoped InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H} {x y v w : H} {B t k : ℝ} {a : ℂ}

theorem phase (hB : 0 ≤ B) (z : ℂ) : ∃ a : ℂ, ‖a‖ ≤ B ∧ (a*z).re = B*‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0,by simpa using hB,by simp [hz]⟩
  refine ⟨(B:ℂ)*‖z‖/z,?_,?_⟩
  · rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hB,Real.norm_of_nonneg (norm_nonneg _),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
  rw [div_mul_cancel₀ _ hz,← Complex.ofReal_mul,Complex.ofReal_re]

theorem entry (hB : 0 ≤ B) (hv : ∀ w ∈ budget U B, ⟪v,w⟫_ℝ ≤ ⟪v,y⟫_ℝ)
    (ht : |t| ≤ 1) : B*‖⟪v,U t⟫_ℂ‖ ≤ ⟪v,y⟫_ℝ := by
  obtain ⟨a,ha,he⟩ := phase hB ⟪v,U t⟫_ℂ
  have hh : (⟪v,a • U t⟫_ℂ).re ≤ ⟪v,y⟫_ℝ := hv _ (single ha ht)
  rwa [inner_smul_right,he] at hh

variable [CompleteSpace H]

theorem normal (hB : 0 ≤ B) (U : ℝ → H) (y : H) :
    ∃ p ∈ closure (budget U B), ‖y-p‖^2 ≤ ⟪y-p,y⟫_ℝ ∧
      ∀ t : ℝ, |t| ≤ 1 → B * ‖⟪y-p,U t⟫_ℂ‖ ≤ ⟪y-p,y⟫_ℝ := by
  have hc := (convex U B).closure
  obtain ⟨p,hp,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0,subset_closure (zero hB)⟩ isClosed_closure.isComplete hc y
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp he
  have h₀ := hh 0 (subset_closure (zero hB))
  rw [inner_sub_right,inner_zero_right] at h₀
  have hi : ‖y-p‖^2 = ⟪y-p,y⟫_ℝ - ⟪y-p,p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_right]
  refine ⟨p,hp,by linarith only [hi,h₀],fun t ht => entry hB ?_ ht⟩
  intro w hw
  have hl := hh w (subset_closure hw)
  rw [inner_sub_right] at hl
  linarith only [hl,hi,sq_nonneg ‖y-p‖]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior
end
