module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A family of functions on a half line which is stable under the derivative
and has polynomial bounds at zero consists of functions with a limit at zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every function has a derivative in the family, and grows at most like the power p. -/
@[expose] def Tame (S : Set (ℝ → E)) (p : ℝ) : Prop :=
  ∀ F ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ‖F s‖ ≤ C * s^(-p)

@[expose] def Closed (S : Set (ℝ → E)) : Prop :=
  ∀ F ∈ S, ∃ G ∈ S, ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt F (G s) s

private theorem increment {F G : ℝ → E} {C p : ℝ} (hp : p ≠ 1)
    (hd : ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt F (G s) s) (hG : ∀ s ∈ Ioc (0:ℝ) 1, ‖G s‖ ≤ C * s^(-p))
    {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) (hu : u ≤ 1) :
    ‖F u - F s‖ ≤ C * ((u^(1-p) - s^(1-p)) / (1-p)) := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hB (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun x : ℝ => C * ((x^(1-p) - s^(1-p)) / (1-p))) (C * r^(-p)) r := by
    have h := ((Real.hasDerivAt_rpow_const (p := 1-p) (Or.inl hr.ne')).sub_const (s^(1-p))).div_const (1-p)
    have h' := h.const_mul C
    rwa [show 1 - p - 1 = -p by ring,mul_div_cancel_left₀ _ hp'] at h'
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := s) (b := u)
    (f := fun r => F r - F s) (f' := G)
    (B := fun x : ℝ => C * ((x^(1-p) - s^(1-p)) / (1-p))) (B' := fun r => C * r^(-p))
    (fun r hr => ((hd r ⟨hs.trans_le hr.1,hr.2.trans hu⟩).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun r hr => ((hd r ⟨hs.trans_le hr.1,hr.2.le.trans hu⟩).sub_const _).hasDerivWithinAt)
    (by simp) (fun r hr => (hB r (hs.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => (hB r (hs.trans_le hr.1)).hasDerivWithinAt)
    (fun r hr => hG r ⟨hs.trans_le hr.1,hr.2.le.trans hu⟩)
  exact h ⟨hsu,le_rfl⟩

private theorem improve {S : Set (ℝ → E)} (hc : Closed S) {p : ℝ} (hp : 1 < p) (h : Tame S p) :
    Tame S (p-1) := by
  intro F hF
  obtain ⟨G,hG,hd⟩ := hc F hF
  obtain ⟨C,hC,hb⟩ := h G hG
  have hp' : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨‖F 1‖ + C / (p-1),by positivity,fun s hs => ?_⟩
  have hi := increment hp.ne' hd hb hs.1 hs.2 le_rfl
  rw [Real.one_rpow] at hi
  have h₁ : 1 ≤ s^(-(p-1)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2 (by linarith)
  have h₂ : C * ((1 - s^(1-p)) / (1-p)) ≤ C / (p-1) * s^(-(p-1)) := by
    have he : (1 - s^(1-p)) / (1-p) = (s^(-(p-1)) - 1) / (p-1) := by
      rw [show 1 - p = -(p-1) by ring,div_neg,← neg_div,neg_sub]
    rw [he,div_mul_eq_mul_div,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hp'.le) hC
    linarith
  calc
    ‖F s‖ ≤ ‖F 1‖ + ‖F 1 - F s‖ := by
      have := norm_sub_norm_le (F s) (F 1)
      rw [norm_sub_rev] at this
      linarith
    _ ≤ ‖F 1‖ * s^(-(p-1)) + C / (p-1) * s^(-(p-1)) :=
      add_le_add (le_mul_of_one_le_right (norm_nonneg _) h₁) (hi.trans h₂)
    _ = _ := (add_mul ..).symm

private theorem lower {S : Set (ℝ → E)} (hc : Closed S) (n : ℕ) (h : Tame S (n + 1/2)) :
    Tame S (1/2) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih ?_
    have he := improve hc (by push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]) h
    rwa [show ((n+1:ℕ):ℝ) + 1/2 - 1 = n + 1/2 by push_cast; ring] at he

/-- Polynomially bounded members of a derivative-closed family converge at zero. -/
theorem boundary_limit [CompleteSpace E] {S : Set (ℝ → E)} (hc : Closed S) (n : ℕ)
    (h : Tame S n) {F : ℝ → E} (hF : F ∈ S) : ∃ x, Tendsto F (𝓝[>] 0) (𝓝 x) := by
  have h₀ : Tame S (n + 1/2) := fun F hF => by
    obtain ⟨C,hC,hb⟩ := h F hF
    exact ⟨C,hC,fun s hs => (hb s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith)) hC)⟩
  obtain ⟨G,hG,hd⟩ := hc F hF
  obtain ⟨C,hC,hb⟩ := lower hc n h₀ G hG
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩)
  have hl : Tendsto (fun u : ℝ => C * (2 * u^(1/2:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (fun u : ℝ => C * (2 * u^(1/2:ℝ))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))))
    have := hh.tendsto
    rw [Real.zero_rpow (by norm_num),mul_zero,mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hs⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem (hl.eventually (gt_mem_nhds hε)) (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))))
  refine ⟨F '' Ioc 0 δ,image_mem_map (Ioc_mem_nhdsGT hδ),?_⟩
  have key {s u : ℝ} (h₁ : s ∈ Ioc 0 δ) (h₂ : u ∈ Ioc 0 δ) (hsu : s ≤ u) : dist (F u) (F s) < ε := by
    obtain ⟨h₃,h₄⟩ := hs h₂
    rw [dist_eq_norm]
    refine (increment (by norm_num) hd hb h₁.1 hsu h₄.2).trans_lt (lt_of_le_of_lt ?_ h₃)
    refine mul_le_mul_of_nonneg_left ?_ hC
    have := Real.rpow_nonneg h₁.1.le (1/2:ℝ)
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num,div_le_iff₀ (by norm_num)]
    linarith
  rintro _ ⟨s,h₁,rfl⟩ _ ⟨u,h₂,rfl⟩
  rcases le_total s u with hsu | hsu
  · rw [dist_comm]
    exact key h₁ h₂ hsu
  · exact key h₂ h₁ hsu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
