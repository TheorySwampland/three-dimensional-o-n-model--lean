module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Angle
import Mathlib.Tactic.Linarith

/-! Quiet windows stay quiet after a time shift if one returns to
a coarser table. The transport cost tends to zero on the moving tail. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set
open scoped Topology

variable {M : ℕ → ℝ → ℝ} {T L w : ℕ → ℝ} {D q : ℝ}
  {j k : ℕ → ℕ} {t u : ℕ → ℝ}

theorem move (ht : Window.Transport M T w D) (hj : Tendsto j atTop atTop)
    (hlate : ∀ᶠ i in atTop, T (k i) + 2 * L (k i) ≤ t i)
    (hfit : ∀ᶠ i in atTop, j i ≤ k i ∧ 0 ≤ L (k i) ∧
      |u i| + L (j i) + D * ((k i : ℝ) - j i) ≤ L (k i))
    (hw : Window.Flat (M ∘ k) (L ∘ k) t q) :
    (∀ᶠ i in atTop, T (j i) + 2 * L (j i) ≤ t i + u i) ∧
      Window.Flat (M ∘ j) (L ∘ j) (fun i => t i + u i) q := by
  constructor
  · filter_upwards [hlate, hfit] with i hstart hroom
    obtain ⟨hle, _, hr⟩ := hroom
    have hn := mul_nonneg ht.nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle : (j i : ℝ) ≤ k i))
    linarith only [hstart, hr, hn, ht.threshold hle, neg_le_abs (u i), abs_nonneg (u i)]
  intro ε hε
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp ht.cost _ (half_pos hε)
  obtain ⟨N, hN⟩ := F.exists_nat_subset_range
  filter_upwards [hlate, hfit, hj.eventually ht.chain, hj.eventually_ge_atTop N,
    hw _ (half_pos hε)] with i hstart hroom hc hi hf s hs
  obtain ⟨hle, hL, hr⟩ := hroom
  have hd : Disjoint (Finset.Ico (j i) (k i)) F := by
    refine Finset.disjoint_left.mpr fun d hd hdF => ?_
    exact (Finset.mem_range.mp (hN hdF)).not_ge (hi.trans (Finset.mem_Ico.mp hd).1)
  have hcost := hF _ hd
  rw [Real.norm_eq_abs] at hcost
  have hn := mul_nonneg ht.nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle : (j i : ℝ) ≤ k i))
  change |s - (t i + u i)| ≤ L (j i) at hs
  have hl : -L (k i) ≤ s - t i := by
    linarith only [hr, hn, neg_le_abs (u i), (abs_le.mp hs).1]
  have hu : s + D * ((k i : ℝ) - j i) - t i ≤ L (k i) := by
    linarith only [hr, le_abs_self (u i), (abs_le.mp hs).2]
  obtain ⟨hlo, hhi⟩ := hc (j i) (k i) le_rfl hle s (by linarith only [hl, hL, hstart])
  change ∀ v : ℝ, |v - t i| ≤ L (k i) → |M (k i) v - q| < ε / 2 at hf
  have ha := hf s (abs_le.mpr ⟨hl, by linarith only [hu, hn]⟩)
  have hb := hf (s + D * ((k i : ℝ) - j i)) (abs_le.mpr ⟨by linarith only [hl, hn], hu⟩)
  change |M (j i) s - q| < ε
  exact abs_lt.mpr ⟨by linarith only [hlo, (abs_lt.mp ha).1, hε],
    by linarith only [hhi, (abs_lt.mp hb).2, (abs_lt.mp hcost).2]⟩

theorem half_tendsto (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => k i / 2) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [hk.eventually_ge_atTop (n * 2)] with i hi
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hi

/-- The explicit radius leaves at least a quarter of the window
for moving the center, even after advancing the time labels. -/
theorem shift (ht : Window.Transport M T w D) (hk : Tendsto k atTop atTop)
    (hlate : ∀ᶠ i in atTop, T (k i) + 2 * width D (k i) ≤ t i)
    (hu : ∀ᶠ i in atTop, |u i| ≤ width D (k i) / 4)
    (hw : Window.Flat (M ∘ k) (width D ∘ k) t q) :
    (∀ᶠ i in atTop, T (k i / 2) + 2 * width D (k i / 2) ≤ t i + u i) ∧
      Window.Flat (fun i => M (k i / 2)) (fun i => width D (k i / 2))
        (fun i => t i + u i) q := by
  refine move ht (half_tendsto hk) hlate ?_ hw
  filter_upwards [hu, ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk).eventually_ge_atTop
    (2 * D + 10)] with i hi hbig
  have hh : (↑(k i / 2) : ℝ) * 2 ≤ k i := by
    exact_mod_cast Nat.div_mul_le_self (k i) 2
  refine ⟨Nat.div_le_self _ _, ?_, ?_⟩
  · exact mul_nonneg (by linarith only [ht.nonneg])
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  · change 2 * D + 10 ≤ (k i : ℝ) at hbig
    unfold width at *
    linarith only [hi, hh, hbig, mul_le_mul_of_nonneg_left hh ht.nonneg,
      (Nat.cast_nonneg (k i) : (0 : ℝ) ≤ k i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
