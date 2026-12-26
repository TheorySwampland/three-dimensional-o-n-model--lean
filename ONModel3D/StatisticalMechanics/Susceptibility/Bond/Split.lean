module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Choice

/-! Delete edges across the sign partition and restore each side to its full couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond

open MeasureTheory Finset QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance spread)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Bridge.Graph I E} {f q : I → ℝ}

variable {g₀ : Bridge.Graph I E} {u w : I → ℝ}

theorem Best.side (h : Best g₀ g q f) (D : Finset I)
    (hd : ∀ e, 0 < g.weaken q e → (g.left e ∈ D ↔ g.right e ∈ D))
    (hw : 0 ≤ w) (hle : u ≤ w) {x : I} (hx : x ∈ D) (hs : 0 ≤ spread g u q x) :
    u x * spread g u q x ≤ w x * spread g₀ w (single D) x := by
  refine mul_le_mul (hle x) ?_ hs (hw x)
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ D
  · exact mul_le_mul (hle y) (Optimal.restore h D hd x y hx hy)
      (response_nonneg _ _ _ _) (hw y)
  rw [Optimal.separate g q hd x y hx hy,mul_zero]
  exact mul_nonneg (hw y) (response_nonneg _ _ _ _)

theorem Best.local_bound (hu : 0 ≤ u) (hw : 0 ≤ w) (h : Best g₀ g q (u-w)) (x : I) :
    let D := positive g q (u-w)
    (u x-w x) * spread g (u-w) q x ≤
      u x * spread g₀ u (single D) x + w x * spread g₀ w (single Dᶜ) x := by
  let D := positive g q (u-w)
  by_cases hx : 0 < spread g (u-w) q x
  · exact (h.side D h.active hu (sub_le_self _ hw) ((mem_positive x).mpr hx) hx.le).trans
      (le_add_of_nonneg_right (mul_nonneg (hw x) (Chain.spread_nonneg _ hw _ _)))
  have hy : x ∈ Dᶜ := mem_compl.mpr (fun hx' => hx ((mem_positive x).mp hx'))
  have ht (e : E) (he : 0 < g.weaken q e) : g.left e ∈ Dᶜ ↔ g.right e ∈ Dᶜ := by
    rw [mem_compl,mem_compl]
    exact not_congr (h.active e he)
  have he : spread g (w-u) q x = -spread g (u-w) q x := by
    simp only [show w-u = -(u-w) by abel,spread,Pi.neg_apply,neg_mul,sum_neg_distrib]
  have hh := h.side Dᶜ ht hw (sub_le_self w hu) hy
    ((neg_nonneg.mpr (le_of_not_gt hx)).trans_eq he.symm)
  rw [he,Pi.sub_apply,← neg_sub (u x) (w x),neg_mul_neg] at hh
  exact hh.trans (le_add_of_nonneg_left (mul_nonneg (hu x) (Chain.spread_nonneg _ hu _ _)))

/-- The negative-source partition inequality, kelvin/bond.md (2). -/
theorem split (g₀ : Bridge.Graph I E) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    ∃ D : Finset I, variance g₀ (u-w) 1 ≤
      variance g₀ u (single D) + variance g₀ w (single Dᶜ) := by
  obtain ⟨g,q,h⟩ := Optimal.exists_best g₀ (u-w)
  refine ⟨positive g q (u-w),(h.max g₀ ⟨rfl,rfl,le_rfl⟩ 1 zero_le_one le_rfl).trans ?_⟩
  rw [variance,variance,variance,← sum_add_distrib]
  exact sum_le_sum fun x _ => h.local_bound hu hw x

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond
end
