module

public import UniqueCFT.Analysis.Modular.Logarithm.Strip
import UniqueCFT.Analysis.Modular.Periodic.Strip
import Mathlib.Tactic.Linarith

/-! On the standard real subspace, real orthogonality to a modular orbit
implies complex orthogonality. The products of two strip amplitudes are periodic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (power power_le power_analytic power_real power_top)
open Complex Filter
open scoped Topology InnerProductSpace Real ComplexConjugate

private theorem zero_edge {f g : ℂ → ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ f Borchers.interior) (hg : DifferentiableOn ℂ g Borchers.interior)
    (hfc : ContinuousOn f Borchers.strip) (hgc : ContinuousOn g Borchers.strip)
    (hfb : ∀ z ∈ Borchers.strip, ‖f z‖ ≤ c) (hgb : ∀ z ∈ Borchers.strip, ‖g z‖ ≤ c)
    (h₁ : ∀ t : ℝ, f (t + π*I) = g t) (h₂ : ∀ t : ℝ, g (t + π*I) = -f t) : f 0 = 0 := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hfb 0 ⟨le_rfl,Real.pi_pos.le⟩)
  have hσ {u v : ℂ → ℂ} (hu : ∀ z ∈ Borchers.strip, ‖u z‖ ≤ c)
      (hv : ∀ z ∈ Borchers.strip, ‖v z‖ ≤ c) (z : ℂ) (hz : 0 ≤ z.im) (hz' : z.im ≤ π) :
      ‖(u*v) z‖ ≤ c*c := by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hu z ⟨hz,hz'⟩) (hv z ⟨hz,hz'⟩) (norm_nonneg _) hc
  have hs : g 0 * g 0 = f 0 * f 0 :=
    (strip_constant Real.pi_pos (hf.mul hf) (hg.mul hg) (hfc.mul hfc) (hgc.mul hgc)
      (hσ hfb hfb) (hσ hgb hgb) (fun t => by simp only [Pi.mul_apply,h₁])
      (fun t => by simp only [Pi.mul_apply,h₂,neg_mul_neg]) 0 le_rfl Real.pi_pos.le).2
  have hp : -(f 0 * g 0) = f 0 * g 0 :=
    (strip_constant Real.pi_pos (hf.mul hg) (hf.mul hg).neg (hfc.mul hgc) (hfc.mul hgc).neg
      (hσ hfb hgb) (fun z hz hz' => by rw [Pi.neg_apply,norm_neg]; exact hσ hfb hgb z hz hz')
      (fun t => by simp only [Pi.mul_apply,Pi.neg_apply,h₁,h₂,mul_neg,mul_comm (g t) (f t)])
      (fun t => by simp only [Pi.mul_apply,Pi.neg_apply,h₁,h₂,mul_neg,neg_neg,mul_comm (g t) (f t)])
      0 le_rfl Real.pi_pos.le).2
  have hz : f 0 * g 0 = 0 := by
    have hi := congrArg Complex.re hp
    have hj := congrArg Complex.im hp
    rw [neg_re] at hi
    rw [neg_im] at hj
    exact Complex.ext (by rw [zero_re]; linarith only [hi]) (by rw [zero_im]; linarith only [hj])
  rcases mul_eq_zero.mp hz with he|he
  · exact he
  rw [he,zero_mul] at hs
  exact (mul_eq_zero.mp hs.symm).elim id id

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x b : E}

theorem strip_orthogonal (hx : x ∈ S.toClosedSubmodule) (hb : b ∈ S.toClosedSubmodule)
    (ho : ∀ t, (⟪b,motion S t x⟫_ℂ).re = 0) : ⟪b,x⟫_ℂ = 0 := by
  have hg := Graph.fixed (S := S) hx
  let f (u : E) (z : ℂ) := ⟪u,power S x z⟫_ℂ
  have hd (u : E) : DifferentiableOn ℂ (f u) Borchers.interior :=
    (innerSL ℂ u).differentiable.comp_differentiableOn (power_analytic hg).1
  have hc (u : E) : ContinuousOn (f u) Borchers.strip :=
    (innerSL ℂ u).continuous.comp_continuousOn (power_analytic hg).2
  have ht (u : E) (z : ℂ) (hz : z ∈ Borchers.strip) : ‖f u z‖ ≤ ‖u‖ * ‖x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((power_le hg hz).trans_eq (max_self _)) (norm_nonneg _))
  have he := zero_edge (hd b) (hd (polar S b)) (hc _) (hc _) (ht b)
    (fun z hz => by simpa only [(polar S).norm_map] using ht (polar S b) z hz)
    (fun t => by
      unfold f
      rw [power_real hg,power_top hg]
      exact (Graph.fixed (S := S) hb).inner_polar (hg.motion t))
    (fun t => by
      unfold f
      rw [power_real hg,power_top hg]
      have hi : ⟪polar S b,polar S (motion S t x)⟫_ℂ = ⟪motion S t x,b⟫_ℂ := conjugation_inner S _ _
      rw [hi,← inner_conj_symm]
      exact Complex.ext (by rw [conj_re,neg_re,ho,neg_zero]) (by rw [conj_im,neg_im]))
  have hi := power_real hg 0
  rw [ofReal_zero,motion_zero] at hi
  unfold f at he
  rwa [hi] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
