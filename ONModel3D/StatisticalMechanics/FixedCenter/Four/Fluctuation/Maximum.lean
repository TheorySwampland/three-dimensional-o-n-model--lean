module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Physical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A real noise maximum forces either a large complex excursion
or a large center. The deterministic drift over the observation
interval has norm at most the total time times the central modulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open Four.Stream

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b L : ℝ}

theorem real_le (x : Mesh.State (Index E)) (i : Index E) :
    |x i| ≤ ‖point x i.1‖ := by
  rcases i with ⟨i,k⟩
  fin_cases k
  · exact Complex.abs_re_le_norm (point x i)
  · exact Complex.abs_im_le_norm (point x i)

theorem point_le (G : Graph N V E) (q : Base N V E) (x : Mesh.State (Index E))
    {s : ℝ} (hs : 0 < s) (i : Branch E) :
    ‖point x i‖ ≤ ‖G.Z q s x i - 1‖ + s * ‖q.2 (i.1.1,i.2)‖ := by
  have he : point x i = G.Z q s x i - 1 - (s:ℂ) * G.drift q i := by
    rw [Graph.Z, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left (drift_le G q i) hs.le

theorem maximum_cases (G : Graph N V E) (i : Index E) (hΔ : 0 < Δ)
    (hb : 0 < b) (hb' : b ≤ 1) (hm : (m:ℝ)*Δ ≤ b) (ω : World N V E m)
    (h : L*√b ≤ Mesh.maximum ω.2 i) :
    L/2 ≤ ‖ω.1.2 (i.1.1.1,i.1.2)‖ ∨
      ∃ j, L/2 * √b ≤ ‖(G.path Δ ω).2 i.1 j - 1‖ := by
  by_cases hc : L/2 ≤ ‖ω.1.2 (i.1.1.1,i.1.2)‖
  · exact Or.inl hc
  have hL : 0 < L := by linarith only [hc, norm_nonneg (ω.1.2 (i.1.1.1,i.1.2))]
  obtain ⟨k,hk,_⟩ := Mesh.first_hit h
  have hk0 : k.val ≠ 0 := by
    intro he
    rw [he, Mesh.X_zero, Pi.zero_apply, abs_zero] at hk
    exact not_le.mpr (by positivity) hk
  let j : Fin m := ⟨k.val - 1, by omega⟩
  have he : j.val + 1 = k.val := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
  have hs := Buffer.time_pos hΔ j
  have hb'' : b ≤ √b := Real.le_sqrt_of_sq_le (by nlinarith)
  have ht := mul_le_mul (((Buffer.time_le hΔ j).trans hm).trans hb'') (le_of_not_ge hc)
    (norm_nonneg _) (Real.sqrt_nonneg b)
  refine Or.inr ⟨j,?_⟩
  change L/2 * √b ≤ ‖G.Z ω.1 (Polar.time Δ j) (Mesh.X ω.2 (j.val+1)) i.1 - 1‖
  rw [he]
  have hu := (hk.trans (real_le _ i)).trans
    (point_le G ω.1 (Mesh.X ω.2 k.val) hs i.1)
  linarith only [hu, ht]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
