module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Parameter
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Increase
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Small

/-! Supporting planes of the finite-volume pressure and the endpoint
estimate in the lattice model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure

open LeeYang PhaseDiagram Moderate
open Moderate.Pressure (pressure outer volume volume_pos plane field continuous_dyadic
  continuous_plane continuous_field planar_eq level_eq planeRatio growth)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {u s h : ℝ}

def ratio (N : ℕ+) : ℝ := ((N : ℕ) - 2 : ℝ) / (N : ℕ)

theorem ratio_pos (hN : 8 ≤ N.val) : 0 < ratio N := by
  have h2 : (2 : ℝ) < (N : ℕ) := by exact_mod_cast (show 2 < N.val by omega)
  exact div_pos (sub_pos.mpr h2) (by positivity)

theorem ratio_le (N : ℕ+) : ratio N ≤ 1 :=
  (div_le_one (by positivity : (0 : ℝ) < (N : ℕ))).mpr (sub_le_self _ (by norm_num))

theorem support (hab : a ≠ b) (hc : c ∈ outer a b) (s h t g : ℝ) :
    (t - s) * (2 / (N : ℕ) + ratio N * excess β a b c k s h) +
        (g - h) * level β a b k s h ≤
      pressure β a b k t g - pressure β a b k s h := by
  have hH := continuous_dyadic β a b k s h
  have hP := LayerBridge.Capacity.mean_sub_le_log_partition hH (continuous_dyadic β a b k t g)
  have e : (fun σ => dyadicAction β a b k t g σ - dyadicAction β a b k s h σ) =
      fun σ => (t - s) * plane a b σ + (g - h) * Moderate.Pressure.field a σ := by
    funext σ
    simp only [dyadicAction, pendantAction, plane, Moderate.Pressure.field]
    ring
  rw [e, LayerBridge.Capacity.mean_add _ ((continuous_plane a b).const_mul _)
    ((continuous_field a).const_mul _) hH, LayerBridge.Capacity.mean_const_mul,
    LayerBridge.Capacity.mean_const_mul] at hP
  rw [ratio, ← planar_eq hab hc, level_eq, pressure, pressure, ← sub_div,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hP (volume_pos _).le

/-- At the endpoint, the entire field term is bounded by the fixed product. -/
theorem endpoint (hN : 8 ≤ N.val) (hβ : 0 ≤ β) (hab : a ≠ b) (hc : c ∈ outer a b)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hu : 0 ≤ u) (hD : excess β a b c k s h ≤ u) :
    growth β a b k (s * planeRatio N) ≤
      volume k * (h * level β a b k s h + s * u) := by
  have h1 : growth β a b k (s * planeRatio N) ≤
      Real.log (partition (dyadicAction β a b k s 0)) -
        Real.log (partition (dyadicAction β a b k 0 0)) - volume k * (s * (2 / (N : ℕ))) :=
    Moderate.Pressure.log_plane_le β (dyadicProjection k) a b s
  have h2 := Moderate.Pressure.level_le_pressure (β := β) (a := a) (b := b) k s 0 h
  have h3 := Moderate.Pressure.level_nonneg hβ hab k hs (le_refl 0)
  have h4 := support (β := β) (k := k) hab hc s h 0 0
  have hV := volume_pos k
  have h5 := (mul_le_mul_of_nonneg_left hD (ratio_pos hN).le).trans
    (mul_le_of_le_one_left hu (ratio_le N))
  rw [pressure, pressure, ← sub_div, le_div_iff₀ hV] at h4
  rw [sub_zero] at h2
  linarith only [h1, h2, h4, mul_nonneg hV.le (mul_nonneg hh h3),
    mul_le_mul_of_nonneg_left h5 (mul_nonneg hV.le hs)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure
end
