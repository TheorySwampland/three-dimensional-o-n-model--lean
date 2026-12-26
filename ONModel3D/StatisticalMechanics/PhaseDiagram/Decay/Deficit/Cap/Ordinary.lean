module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Mark

/-! The ordinary low thresholds are paid by one moment at the end of the segment
and the maximal inequality. This is the first use of slow/cap.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report

open Table.Partition (size size_nonneg size_sq)

namespace Trial

variable {N : ℕ+} {S : Finset Site} {K r : ℕ} (T : Trial N S K r)
    {e : Fin r} {B : Finset (Fin r)} {a b y : ℝ}

/-- Terminal low moment bound in a polynomial scale `b`. -/
def Moment (b : ℝ) : Prop :=
  ∀ (e : Fin r) (t : ℤ) (u : ℝ), 1/T.R ≤ u → u ≤ 1 → ∀ B : Finset (Fin r), #B ≤ 3 →
    T.tree.moment 2000 (fun ξ => size (T.M e (band S t u T.R) B T.H ξ)) ≤
      b * factor e (u ^ (1/25 : ℝ)) B

abbrev region (z : Index T.R) := band S (Index.left z) (Index.width z) T.R

theorem moment_square (hb : 0 ≤ b) (h : T.Moment b) (e : Fin r) (hB : #B ≤ 3) :
    T.tree.mean (fun ξ => size (T.M e Set.univ B T.H ξ)^2) ≤ b^2 := by
  have h₁ := h e 0 1 T.width_one le_rfl B hB
  have he : factor e 1 B = 1 := by unfold factor; simp
  rw [T.band_one,Real.one_rpow,he,mul_one] at h₁
  have h₂ := (T.tree.moment_le_moment (p := 2) (by norm_num) (by norm_num : (2:ℝ) ≤ 2000) _).trans h₁
  rw [T.tree.moment_le_iff (by norm_num) hb] at h₂
  simpa only [Real.rpow_two,sq_abs] using h₂

theorem ordinary_one (ha : 0 < a) (hy : 0 ≤ y) (he : 8*b ≤ a*y) (h : T.Moment b)
    (e : Fin r) (hB : #B ≤ 3) (z : Index T.R) :
    Usually T.tree (fun ξ => ∀ k ≤ T.H, size (T.M e (T.region z) B k ξ) ≤
      a/4 * factor e (Index.width z ^ (1/50:ℝ)) B)
      (y^2000 * factor e (Index.width z ^ 3) B) := by
  obtain ⟨Y,hY,hy'⟩ := (T.M_closed e (T.region z) B).maximal
    (h e _ _ (Index.ge z) (Index.le z) B hB)
  have h₀ := Index.pos z
  have hp : 0 < a/4 * factor e (Index.width z ^ (1/50:ℝ)) B :=
    mul_pos (by positivity) (factor_pos _ _ (by positivity))
  refine (Usually.label (X := Y) hp hy h₀.le (Index.le z) ?_).imp fun ξ hξ k hk =>
    (hy' k hk ξ).trans hξ
  refine hY.trans ?_
  rw [← mul_assoc,mul_mul_mul_comm,factor_mul,← Real.rpow_add h₀]
  exact mul_le_mul (by linarith) (factor_rpow e B h₀ (Index.le z) (by norm_num))
    (factor_nonneg _ (by positivity) _) (by positivity)

theorem ordinary_block (ha : 0 < a) (hy : 0 ≤ y) (he : 8*b ≤ a*y) (h : T.Moment b)
    (e : Fin r) (hB : #B ≤ 3) :
    Usually T.tree (fun ξ => ∀ t (u : ℝ), 1/T.R ≤ u → u ≤ 1 → ∀ k ≤ T.H,
      size (T.M e (band S t u T.R) B k ξ) ≤ a * factor e (u ^ (1/50:ℝ)) B)
        (y^2000 * 128) := by
  have hf := Usually.index T.Rpos (show 0 ≤ y^2000 by positivity)
    (T.ordinary_one ha hy he h e hB) (fun hn i j ξ hi => by
      simp only [T.M_irrel hn (T.region j) (T.region i),factor,ite_eq_right hn] at hi ⊢
      exact hi)
  refine hf.imp fun ξ hξ t u hu hv k hk => ?_
  obtain ⟨z,hz,hz'⟩ := Index.cover T.Rpos T.slab t u hu hv
  have hu₀ : 0 < u := lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr T.Rpos)) hu
  refine (T.M_mono hz e B k ξ).trans ((hξ z k hk).trans ?_)
  have hh : Index.width z ^ (1/50:ℝ) ≤ 4 * u ^ (1/50:ℝ) := by
    refine (Real.rpow_le_rpow (Index.pos z).le hz' (by norm_num : (0:ℝ) ≤ 1/50)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hu₀.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  unfold factor
  split_ifs
  · exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ a/4)).trans_eq (by ring)
  linarith

theorem ordinary (hr : 1 ≤ r) (ha : 0 < a) (hy : 0 ≤ y) (he : 8*b ≤ a*y) (h : T.Moment b) :
    Usually T.tree (fun ξ => ∀ k ≤ T.H, T.Ordinary a k ξ)
      (r * (4 * (r:ℝ)^3 * (y^2000 * 128))) := by
  have h₁ := Usually.each fun e : Fin r => Usually.low hr (by positivity : 0 ≤ y^2000 * 128)
    fun _ hB => T.ordinary_block ha hy he h e hB
  rw [Fintype.card_fin] at h₁
  exact h₁.imp fun ξ hξ k hk e t u hu hv B hb => hξ e B hb t u hu hv k hk

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
