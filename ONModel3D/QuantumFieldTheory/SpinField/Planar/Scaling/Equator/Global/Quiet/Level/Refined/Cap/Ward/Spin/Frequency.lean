module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Ladder
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Periodicity excludes half-integral spin. The norm of each
single-axis generator on a spin space is at most the spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open StressTensor.Unitarity
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {β t : ℝ} {x y : E}

open Real

private theorem period (R : Turn A.X) (hp : ∀ u, R.move (2*π) u = u)
    (hu : ‖x‖ = 1) (he : A.X (A.X x) = -(‖A.X x‖^2) • x) :
    ∃ k : ℤ, (k:ℝ) = ‖A.X x‖ := by
  let r := ‖A.X x‖
  by_cases hr : r = 0
  · exact ⟨0,(Int.cast_zero).trans hr.symm⟩
  let f (t : ℝ) := ⟪x,R.move t x⟫
  let g (t : ℝ) := ⟪x,R.move t (A.X x)⟫
  have h₁ (t : ℝ) : HasDerivAt f (g t) t := by
    simpa only [f,g,← R.commute,inner_zero_left,add_zero] using
      (hasDerivAt_const t x).inner ℝ (R.deriv t x)
  have h₂ (t : ℝ) : HasDerivAt g (-(r^2) * f t) t := by
    simpa only [f,g,r,← R.commute,he,map_smul,real_inner_smul_right,inner_zero_left,add_zero]
      using (hasDerivAt_const t x).inner ℝ (R.deriv t (A.X x))
  let p (t : ℝ) := r * f t * cos (r*t) - g t * sin (r*t)
  have hd (t : ℝ) : HasDerivAt p 0 t := by
    have h := (hasDerivAt_id' t).const_mul r
    convert (((h₁ t).const_mul r).mul h.cos).sub ((h₂ t).mul h.sin) using 1
    ring
  have hz : ⟪x,A.X x⟫ = 0 := by
    have hs := A.skewX x x
    rw [real_inner_comm x (A.X x)] at hs
    linarith only [hs]
  have hv := is_const_of_deriv_eq_zero (f := p) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) (2*π) 0
  simp only [p,f,g,hp,R.zero,hz,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,zero_mul,
    sub_zero,mul_zero,cos_zero] at hv
  have hc : cos (r*(2*π)) = 1 := mul_left_cancel₀ hr (hv.trans (mul_one r).symm)
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hc
  exact ⟨k,mul_right_cancel₀ (mul_pos zero_lt_two pi_pos).ne' hk⟩

variable [FiniteDimensional ℝ E]

theorem natural (R : Turn A.X) (hp : ∀ u, R.move (2*Real.pi) u = u)
    (hx : x ∈ sector A β) (hn : x ≠ 0) :
    ∃ m : ℕ, β = (m:ℝ)*(m+1) := by
  obtain ⟨u,hu,he,hβ,_⟩ := maximum A hx hn
  obtain ⟨k,hk⟩ := period A R hp hu he
  change (k:ℝ) = ‖A.X u‖ at hk
  have hn' : 0 ≤ (k:ℝ) := hk.symm ▸ norm_nonneg _
  have hn'' : 0 ≤ k := by exact_mod_cast hn'
  have hcast : (k.toNat:ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn''
  exact ⟨k.toNat,by rw [hcast,hk,hβ]⟩

theorem total (R : Turn A.X) (hp : ∀ u, R.move (2*Real.pi) u = u) :
    Submodule.span ℝ {v : E | ∃ m : ℕ, A.C v = ((m:ℝ)*(m+1)) • v} = ⊤ := by
  apply top_unique
  rw [← Submodule.orthogonal_eq_bot_iff.mp
    (symmetric A).orthogonalComplement_iSup_eigenspaces_eq_bot]
  apply iSup_le
  intro β v hv
  by_cases hn : v = 0
  · rw [hn]
    exact Submodule.zero_mem _
  obtain ⟨m,hm⟩ := natural A R hp (β := β) hv hn
  exact Submodule.subset_span ⟨m,by rw [← hm]; exact (mem_sector A).mp hv⟩

theorem speed {m : ℕ} (hx : A.C x = ((m:ℝ)*(m+1)) • x) :
    ‖A.X x‖ ≤ m * ‖x‖ := by
  by_cases hn : x = 0
  · simp only [hn,map_zero,norm_zero,mul_zero,le_refl]
  have hm := (mem_sector A).mpr hx
  obtain ⟨u,_,_,he,hbound⟩ := maximum A hm hn
  have hp : 0 < (m:ℝ) + ‖A.X u‖ + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) one_pos
  have hz : ((m:ℝ) - ‖A.X u‖) * ((m:ℝ) + ‖A.X u‖ + 1) = 0 := by
    linarith only [he]
  rw [sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')]
  exact hbound x hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
