module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! An estimate of all real functionals up to a multiple of their norm
places a pair near the dominated pairs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem dominated_convex {g : Set (E × E)} {K : ℝ} : Convex ℝ {x | Dominated g K x} := by
  intro x hx y hy a b ha hb hab l m hm
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  have h₁ := mul_le_mul_of_nonneg_left (hx l m hm) ha
  have h₂ := mul_le_mul_of_nonneg_left (hy l m hm) hb
  calc
    _ ≤ a * (K*m) + b * (K*m) := add_le_add h₁ h₂
    _ = K*m := by rw [← add_mul,hab,one_mul]

/-- Functional estimates with an error give a nearby dominated pair. -/
theorem near {g : Set (E × E)} (hg : g.Nonempty) {K e δ : ℝ} (hK : 0 < K) (he : 0 ≤ e) (hδ : 0 < δ)
    {x : E × E} (h : ∀ (l : E × E →L[ℝ] ℝ) (m : ℝ), (∀ v ∈ g, |l v| ≤ m) → |l x| ≤ K*m + e*‖l‖) :
    ∃ y, Dominated g K y ∧ ‖x-y‖ ≤ e+δ := by
  by_contra! hn
  have hd : Disjoint (ball x (e+δ)) {y | Dominated g K y} := by
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at hy
    exact absurd (hn y hy') (not_lt.mpr hy.le)
  obtain ⟨l,u,h₁,h₂⟩ := geometric_hahn_banach_open (convex_ball x (e+δ)) isOpen_ball dominated_convex hd
  have hs (v : E × E) (hv : v ∈ g) (s : ℝ) (hs : |s| = K) : Dominated g K (s • v) := by
    intro l m hm
    rw [map_smul,smul_eq_mul,abs_mul,hs]
    exact mul_le_mul_of_nonneg_left (hm v hv) hK.le
  have hm (v : E × E) (hv : v ∈ g) : |l v| ≤ -u/K := by
    have h₃ := h₂ _ (hs v hv K (abs_of_pos hK))
    have h₄ := h₂ _ (hs v hv (-K) (by rw [abs_neg,abs_of_pos hK]))
    rw [map_smul,smul_eq_mul] at h₃ h₄
    rw [abs_le,le_div_iff₀ hK,neg_div,neg_neg,div_le_iff₀ hK]
    constructor <;> linarith only [h₃,h₄]
  have hx := h l _ hm
  rw [mul_div_cancel₀ _ hK.ne'] at hx
  -- the ball reaches the value of l at x increased by almost its norm
  have hb : l x + (e+δ)*‖l‖ ≤ u := by
    have hpos : 0 < e+δ := by linarith only [he,hδ]
    rw [← sub_nonneg]
    by_contra! hneg
    have hl : (u - l x)/(e+δ) < ‖l‖ := by rw [div_lt_iff₀ hpos]; linarith only [hneg]
    obtain ⟨v,hv,hv'⟩ := l.exists_lt_apply_of_lt_opNorm hl
    obtain ⟨s,hs₁,hs₂⟩ : ∃ s : ℝ, |s| = 1 ∧ s * l v = ‖l v‖ := by
      rcases le_total 0 (l v) with h | h
      · exact ⟨1,abs_one,by rw [one_mul,Real.norm_of_nonneg h]⟩
      · exact ⟨-1,by rw [abs_neg,abs_one],by rw [neg_one_mul,Real.norm_of_nonpos h]⟩
    have hin : x + ((e+δ)*s) • v ∈ ball x (e+δ) := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_mul,Real.norm_of_nonneg hpos.le,
        Real.norm_eq_abs,hs₁,mul_one]
      exact mul_lt_of_lt_one_right hpos hv
    have h₃ := h₁ _ hin
    rw [map_add,map_smul,smul_eq_mul,mul_assoc,hs₂] at h₃
    rw [div_lt_iff₀ hpos] at hv'
    linarith only [h₃,hv']
  have hl₀ : 0 < ‖l‖ := by
    refine (norm_nonneg l).lt_of_ne' fun hz => ?_
    have hx₀ := l.le_opNorm x
    rw [hz,zero_mul] at hx₀
    have hx₁ : l x = 0 := norm_le_zero_iff.mp hx₀
    have h₃ := h₁ x (mem_ball_self (by linarith only [he,hδ]))
    have h₄ := h₂ 0 fun l m hm => by
      obtain ⟨v,hv⟩ := hg
      rw [map_zero,abs_zero]
      exact mul_nonneg hK.le ((abs_nonneg _).trans (hm v hv))
    rw [map_zero] at h₄
    rw [hx₁] at h₃
    exact absurd (h₃.trans_le h₄) (lt_irrefl _)
  have hh := (abs_le.mp hx).1
  nlinarith only [hh,hb,mul_pos hδ hl₀,hl₀,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
