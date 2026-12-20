module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For the planar spin, the rotation functional determines the ratio
of the shifted fourth and second harmonics. Two inclinations and the
even projection then force both cosine vectors to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def planarShift (C S : V) (φ : ℝ) : V := cos φ • C + sin φ • S

theorem planarShift_four_eq_smul (D : V →ₗ[ℝ] ℝ) {C₂ S₂ C₄ S₄ : V} {b₂ b₄ α : ℝ}
    (hb₂ : 0 < b₂) (hDC₂ : D C₂ = 0) (hDS₂ : D S₂ = 2*b₂)
    (hDC₄ : D C₄ = 0) (hDS₄ : D S₄ = 4*b₄)
    (ha : 0 < α) (ha' : α < π/2)
    (h : ¬ LinearIndependent ℝ ![planarShift C₂ S₂ (2*α),planarShift C₄ S₄ (4*α)]) :
    planarShift C₄ S₄ (4*α) = (4*b₄ / b₂ * cos (2*α)) • planarShift C₂ S₂ (2*α) := by
  have hs : 0 < sin (2*α) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h₂ : D (planarShift C₂ S₂ (2*α)) = sin (2*α) * (2*b₂) := by
    simp only [planarShift,map_add,map_smul,hDC₂,hDS₂,mul_zero,zero_add,smul_eq_mul]
  have h₄ : D (planarShift C₄ S₄ (4*α)) = sin (4*α) * (4*b₄) := by
    simp only [planarShift,map_add,map_smul,hDC₄,hDS₄,mul_zero,zero_add,smul_eq_mul]
  have hn : sin (2*α) * (2*b₂) ≠ 0 := by positivity
  have hq : planarShift C₂ S₂ (2*α) ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₂
    exact hn h₂.symm
  have hspan : planarShift C₄ S₄ (4*α) ∈ Submodule.span ℝ {planarShift C₂ S₂ (2*α)} := by
    by_contra hout
    exact h ((LinearIndependent.pair_iff' hq).mpr fun c hc =>
      hout (Submodule.mem_span_singleton.mpr ⟨c,hc⟩))
  rw [xy_eq_smul_of_span D hspan h₄ h₂ hn]
  congr 1
  rw [show 4*α = 2*(2*α) by ring,sin_two_mul]
  field_simp

theorem planar_cos_zero (D : V →ₗ[ℝ] ℝ) (E : V →ₗ[ℝ] V) (C₂ S₂ C₄ S₄ : V)
    {b₂ b₄ : ℝ} (hb₂ : 0 < b₂) (hb₄ : 0 < b₄)
    (hDC₂ : D C₂ = 0) (hDS₂ : D S₂ = 2*b₂) (hDC₄ : D C₄ = 0) (hDS₄ : D S₄ = 4*b₄)
    (hEC₂ : E C₂ = C₂) (hES₂ : E S₂ = 0) (hEC₄ : E C₄ = C₄) (hES₄ : E S₄ = 0)
    (h : ∀ α : ℝ, ¬ LinearIndependent ℝ ![planarShift C₂ S₂ (2*α),planarShift C₄ S₄ (4*α)]) :
    C₂ = 0 ∧ C₄ = 0 := by
  have hangle (α : ℝ) (ha : 0 < α) (ha' : α < π/2) :=
    planarShift_four_eq_smul D hb₂ hDC₂ hDS₂ hDC₄ hDS₄ ha ha' (h α)
  have hfour := hangle (π/4) (by positivity) (by linarith [pi_pos])
  rw [show 4*(π/4) = π by ring,show 2*(π/4) = π/2 by ring,cos_pi_div_two,
    mul_zero,zero_smul] at hfour
  have hz₄ : C₄ = 0 := by simpa [planarShift] using hfour
  have htwo := congrArg E (hangle (π/8) (by positivity) (by linarith [pi_pos]))
  rw [show 4*(π/8) = π/2 by ring,show 2*(π/8) = π/4 by ring] at htwo
  simp only [planarShift,map_add,map_smul,hEC₂,hES₂,hEC₄,hES₄,smul_zero,add_zero] at htwo
  simp only [cos_pi_div_two,zero_smul,cos_pi_div_four,smul_smul] at htwo
  have hn : 4*b₄ / b₂ * (√2 / 2) * (√2 / 2) ≠ 0 := by positivity
  exact ⟨(smul_eq_zero_iff_right hn).mp htwo.symm,hz₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
