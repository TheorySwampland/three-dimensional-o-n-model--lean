module

public import ONModel3D.StatisticalMechanics.Cylinder.Separation.Disjoint
import Mathlib.Tactic

/-! After the first layer is oriented north, the complement of
the small cap requires either a small first-layer mean or a
displacement of order the angular separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation

open MeasureTheory Filter Direction
open Cylinder.Frame
open Restriction (H)
open Vacuum (turn orthogonal)
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} {β m A b t : ℝ} {r : ℕ}

theorem normal_dist (s v : Layer N L) :
    ‖layerMean s‖ * dist (normal s) (normal v) ≤ 2 * ‖layerMean s - layerMean v‖ := by
  have hv : ‖layerMean v - ‖layerMean s‖ • (normal v).val‖ ≤ ‖layerMean s - layerMean v‖ := by
    have he : layerMean v - ‖layerMean s‖ • (normal v).val =
        (‖layerMean v‖ - ‖layerMean s‖) • (normal v).val := by
      rw [sub_smul, recover_mean]
    rw [he, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [Subtype.dist_eq, dist_eq_norm, ← Real.norm_of_nonneg (norm_nonneg (layerMean s)),
    ← norm_smul, smul_sub, recover_mean, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (layerMean v) _).trans (add_le_add le_rfl hv)

theorem scaled_le {D : ℝ} (hD : 0 ≤ D) (hu : D ≤ 2) : scale m * D ≤ 2 := by
  have hs : scale m ≤ 1/8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  exact (mul_le_mul hs hu hD (by norm_num)).trans (by norm_num)

theorem mem_cap {D : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hu : D ≤ 2)
    {z : Layer N L × Layer N L} (hn : normal z.1 = north N)
    (hz : z ∉ bad N L m (scale m * D)) : z ∈ cap N L m D := by
  obtain ⟨hs,hv⟩ := not_or.mp hz
  have hr := le_of_not_gt hs
  have hx := lt_of_not_ge hv
  have hc : scale m ≤ m/8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hy := hx.trans_le (mul_le_mul_of_nonneg_right hc hD)
  constructor
  · linarith only [norm_sub_norm_le (layerMean z.1) (layerMean z.2),hr,hy,
      mul_le_mul_of_nonneg_left hu hm.le,hm]
  have h := (mul_le_mul_of_nonneg_right hr dist_nonneg).trans (normal_dist z.1 z.2)
  rw [hn, dist_comm] at h
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [h, hy, mul_nonneg hm.le hD]

theorem outside (hm : 0 < m) (g : GroupO N) :
    (cap N L m (dist (column g) (north N)))ᶜ ≤ᵐ[Facing.reference N L β]
      bad N L m (scale m * dist (column g) (north N)) := by
  have hn : ∀ᵐ z ∂Facing.reference N L β, normal z.1 = north N :=
    Measure.quasiMeasurePreserving_fst.ae (Facing.ae_normal N L β)
  filter_upwards [hn] with z hz
  exact fun he => by_contra fun hb => he (mem_cap hm dist_nonneg (distance_le _ _) hz hb)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation
end
