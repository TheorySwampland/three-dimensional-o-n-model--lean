module

public import ONModel3D.StatisticalMechanics.Susceptibility.Riccati.Flow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Removing the regularization and comparing the zero-field and positive-field
row sums, using the differential form of response/scale.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati

open Filter Set
open scoped Topology

namespace Flow

variable {V : Type} [Fintype V] {D : V → V → ℝ → ℝ} (H : Flow D) {h t : ℝ}

include H

theorem choose_regular (x : V) (hh : 0 < h) (hs : h * roots D x h < 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ h ^ 2 * row D x ε h ≤ 1/2 := by
  have hc : Continuous fun ε => h ^ 2 * row D x ε h :=
    continuous_const.mul (continuous_finsetSum _ fun y _ =>
      (continuous_const.add continuous_id).sqrt)
  have he : h ^ 2 * row D x 0 h = h * roots D x h := by
    rw [roots, row, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [regular, add_zero, Real.sqrt_div (H.nonneg x y h), Real.sqrt_sq hh.le]
    field_simp
  have hl := (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hp, hb⟩ := (hpos.and
    (hl.eventually_lt_const (he.trans_lt hs))).exists
  exact ⟨ε, hp, hb.le⟩

theorem roots_small (x : V) (hh : 0 < h) (hs : h * roots D x h < 1/2)
    (ht : t ∈ Ioo 0 h) : roots D x t ≤ t * (h ^ 2)⁻¹ := by
  obtain ⟨ε, hε, he⟩ := H.choose_regular x hh hs
  have hb := backward (F := row D x ε) (fun t _ => H.row_pos x hε t) (fun _ hu => (H.row_deriv x hε hu).differentiableAt)
    (fun _ hu => H.row_riccati x hε hu) hh he ht
  exact (H.root_bound x hε.le ht.1).trans (mul_le_mul_of_nonneg_left hb ht.1.le)

theorem loss_small (x : V) (hh : 0 < h) (hs : h * roots D x h < 1/2)
    (ht : t ∈ Ioo 0 h) : (∑ y, D x y t) / t ≤ (h ^ 3)⁻¹ := by
  have hd : ∑ y, D x y t ≤ roots D x t ^ 2 := by
    have h' := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun y => Real.sqrt (D x y t)) (fun _ _ => Real.sqrt_nonneg _)
    simpa only [roots, Real.sq_sqrt (H.nonneg x _ t)] using h'
  have hb := hd.trans (pow_le_pow_left₀ (roots_nonneg _ _ _) (H.roots_small x hh hs ht) 2)
  refine (div_le_div_of_nonneg_right hb ht.1.le).trans ?_
  have ht₀ := ht.1
  field_simp
  exact ht.2.le

/-- For a row whose derivative is the negative loss divided by the field,
a small initial square-root sum gives a bound all the way down to zero. -/
theorem control (x : V) (hh : 0 < h) (hs : h * roots D x h < 1/2)
    {S : ℝ → ℝ} (hc : Continuous S)
    (hd : ∀ t, 0 < t → HasDerivAt S (-(∑ y, D x y t) / t) t) :
    S 0 ≤ S h + (h ^ 2)⁻¹ := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope S (fun t => -(∑ y, D x y t) / t)
    hh hc.continuousOn (fun t ht => hd t ht.1)
  have h1 := neg_le_neg (H.loss_small x hh hs ht)
  rw [← neg_div, he, sub_zero, le_div_iff₀ hh] at h1
  have h2 : -(h ^ 3)⁻¹ * h = -(h ^ 2)⁻¹ := by field_simp
  linarith only [h1, h2]

end Flow

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Riccati
end
