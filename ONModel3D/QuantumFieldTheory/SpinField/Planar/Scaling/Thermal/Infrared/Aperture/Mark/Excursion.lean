module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Point

/-! Ordered pairs of nearby marks with a large excursion between
them have negligible mass on a flat sequence of heated rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open Record.Contact (Annulus clock)
open Current.Twist.Row.Aperture.Excursion (pairFactor)
open scoped ENNReal
variable {γ : ℕ → ℝ} {u : ℕ → ℕ} {H : ℝ}

theorem small (hb : Bounds) (h : Plateau γ u H) (hH : 0 < H)
    (V : Annulus) (l : ℕ) {v ε : ℝ} (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      mass (row h n) V N (u n) (2*2^(u n-k)) (v*2^(u n-l)) ≤
        ENNReal.ofReal (ε * clock (XY.freeState (γ n)) (u n) *
          clock (XY.freeState (γ n)) (u n-k)) := by
  obtain ⟨m,D,hD,hp⟩ := point hb V l hv
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_gt_atTop m,ht.eventually_ge_atTop
    (pairFactor V * D * Real.sqrt H / ε)] with k hk hs
  filter_upwards [h.large.eventually (eventually_ge_atTop k),h.flat k,
    h.short.eventually_le_const one_pos] with n hn hw hm
  have hr : 2 * (2:ℝ)^(u n-k) ≤ 2^(u n-m) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by omega)
  filter_upwards [hp (row h n) (u n) (by omega) hm] with N hN
  exact (sum_point (row h n) hD (fun x hx y hy e he' => hN x hx y hy e he' _ hr)).trans
    (ENNReal.ofReal_le_ofReal (normalize_marks (row h n) hH hD hn hw ((div_le_iff₀ he).mp hs)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
