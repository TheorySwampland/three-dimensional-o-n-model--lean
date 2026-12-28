module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the near fraction first, then the coarse side length.
The cutoff is an integer number of fine widths, and the same choices
work for every microscopic lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)

private theorem fractions {N b : ℕ} (hN : 1 ≤ N) (hb : N ≤ b) :
    (1+((b/N:ℕ):ℝ))/(b:ℝ) ≤ 2/(N:ℝ) ∧
    (b:ℝ)/((b/N:ℕ):ℝ) ≤ 2*(N:ℝ) := by
  have ht : 1 ≤ b/N := (Nat.le_div_iff_mul_le hN).mpr (by simpa)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hd : 0 < (b:ℝ) := Nat.cast_pos.mpr (hN.trans hb)
  have hu : 0 < ((b/N:ℕ):ℝ) := Nat.cast_pos.mpr ht
  have h₁ : (1+b/N)*N ≤ 2*b := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self b N
    omega
  have h₂ : b ≤ 2*N*(b/N) := by
    have hr := Nat.mod_lt b hN
    have ha := Nat.div_add_mod b N
    have hs : N ≤ N * (b/N) := Nat.le_mul_of_pos_right _ ht
    rw [mul_assoc]
    omega
  rw [div_le_div_iff₀ hd hn,div_le_iff₀ hu]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

private theorem two_costs {A B α ε : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hα : 0 < α) (he : 0 < ε) (q R : ℕ) :
    ∃ N : ℕ, R < N ∧ ∀ᶠ b : ℕ in atTop,
      q ≤ b/N ∧ b/N ≤ b ∧
      A * ((1+((b/N:ℕ):ℝ))/(b:ℝ)) + B * saving α b (b/N) ≤ ε := by
  obtain ⟨N,hN,hR⟩ := (show ∃ N : ℕ, 4*A/ε < (N:ℝ) ∧ R < N from
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*A/ε))).and
      (eventually_gt_atTop R)).exists)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hn' : 1 ≤ N := Nat.cast_pos.mp hn
  have ht : Tendsto (fun b : ℕ => b/N) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (a*N)] with b h
    exact (Nat.le_div_iff_mul_le hn').mpr h
  have hp := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop.comp ht)
  refine ⟨N,hR,?_⟩
  filter_upwards [eventually_ge_atTop N,ht.eventually_ge_atTop q,
    hp.eventually_ge_atTop (2*B*(2*(N:ℝ))^2/ε),hp.eventually_ge_atTop 1] with b h hq h₁ h₂
  obtain ⟨hnr,hfr⟩ := fractions hn' h
  refine ⟨hq,Nat.div_le_self _ _,?_⟩
  let t := ((b/N:ℕ):ℝ)^α
  change 2*B*(2*(N:ℝ))^2/ε ≤ t at h₁
  change 1 ≤ t at h₂
  have hv : t ≤ t^2 := by nlinarith
  have hnear : A * ((1+((b/N:ℕ):ℝ))/(b:ℝ)) ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left hnr ha).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hn]
    rw [div_lt_iff₀ he] at hN
    linarith only [hN]
  have hfar : B * saving α b (b/N) ≤ ε/2 := by
    have hg := pow_le_pow_left₀ (by positivity) hfr 2
    change B * (_ / t^2) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he] at h₁
    linarith only [mul_le_mul_of_nonneg_left hg hb,h₁,mul_le_mul_of_nonneg_right hv he.le]
  linarith only [hnear,hfar]

theorem total_small {M P α ε : ℝ} (C K W : ℝ) (q R : ℕ)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hα : 0 < α) (he : 0 < ε) :
    ∃ N : ℕ, R < N ∧ ∀ᶠ m : ℕ in atTop,
      q ≤ width m/N ∧ width m/N ≤ width m ∧
        total α W M C P K (width m) q (width m/N) ≤ ε := by
  obtain ⟨N,hN,h⟩ := two_costs
    (show 0 ≤ W^2 * (26 * coefficient M C P K q) from
      mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (coefficient_nonneg hM hP)))
    (show 0 ≤ W^2 * farCost M C P by unfold farCost; positivity) hα he q R
  have ht : Tendsto width atTop atTop := tendsto_atTop_mono
    (fun m => show id m ≤ width m by unfold id width; omega) tendsto_id
  refine ⟨N,hN,?_⟩
  filter_upwards [ht.eventually h] with m hm
  exact ⟨hm.1,hm.2.1,le_trans (le_of_eq (by unfold total; ring)) hm.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
