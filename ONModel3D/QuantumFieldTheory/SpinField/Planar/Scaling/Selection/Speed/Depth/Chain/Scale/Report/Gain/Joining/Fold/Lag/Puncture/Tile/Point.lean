module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Region
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bound the two rounding errors for the query and its marked endpoint, and a third error for the short reference length. The directed reference lies on coordinate zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open scoped Topology Classical symmDiff

variable {S : Finset Site} {a v R r δ : ℝ} {x y z : Point 2} {i j : Site}

open Stress.Fixed.Construction.Mesh.Height (embed_norm)

theorem discrepancy (ha : 0 < a) (hx : x ∈ piece a z i)
    (hy : dist (point a j) (y-z) ≤ a) :
    |‖x-y‖ - a*‖i-j‖| ≤ 2*a := by
  have h₁ := Letter.Period.Magnetic.Recovery.Local.Grid.distance ha
    (show x-z ∈ tile a i from hx)
  rw [dist_eq_norm] at hy
  have he : ‖point a i - point a j‖ = a * ‖i-j‖ := by
    rw [point,point,← smul_sub,← map_sub,norm_smul_of_nonneg ha.le,embed_norm]
  rw [← he]
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [show x-y-(point a i-point a j) = (x-z-point a i) + (point a j - (y-z)) by abel]
  exact (norm_add_le ..).trans ((add_le_add h₁ hy).trans_eq (two_mul a).symm)

theorem outer (ha : 0 < a) (hx : x ∈ piece a z i)
    (ho : x ∉ band z R (3*a)) : ‖i‖ ≤ a⁻¹*R ↔ ‖x-z‖ ≤ R := by
  have hb := Letter.Period.Magnetic.Recovery.Local.Grid.distance ha
    (show x-z ∈ tile a i from hx)
  have hh := (abs_norm_sub_norm_le _ _).trans hb
  rw [point,norm_smul_of_nonneg ha.le,embed_norm,abs_le] at hh
  rw [le_inv_mul_iff₀ ha]
  exact preserved ho (by linarith only [hh,ha]) (by linarith only [hh,ha])

theorem hole {d : ℕ} (ha : 0 < a) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hx : x ∈ piece a z i) (hy : dist (point a j) (y-z) ≤ a)
    (hr : |a*d-r| ≤ a) (ho : x ∉ band y (r*δ) (3*a)) :
    d*δ < ‖i-j‖ ↔ r*δ < ‖x-y‖ := by
  have h := abs_le.mp (discrepancy ha hx hy)
  have h₁ : |(a*d-r)*δ| ≤ a := by
    rw [abs_mul,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hδ.2).trans hr
  have hh : a*‖i-j‖ ≤ a*(d*δ) ↔ ‖x-y‖ ≤ r*δ :=
    preserved ho (by linarith only [h,abs_le.mp h₁]) (by linarith only [h,abs_le.mp h₁])
  rw [mul_le_mul_iff_right₀ ha] at hh
  simpa only [not_le] using not_congr hh

theorem length_error (ha : 0 < a) (hr : 0 ≤ r) :
    |a*(⌊r/a⌋₊:ℝ)-r| ≤ a := by
  have h₁ := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hr ha.le))
  have h₂ := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (r/a))
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,ha]

theorem point_axis (a : ℝ) (d : ℕ) : point a (Survey.axis d) = axis (a*d) := by
  funext k
  change a * (((Pi.single 0 (d:ℤ) : Site) k):ℝ) = (Pi.single 0 (a*(d:ℝ)) : Point 2) k
  by_cases hk : k = 0
  · subst k
    simp
  simp [Pi.single_eq_of_ne hk]

theorem axis_error {d : ℕ} (ha : 0 < a) (hd : |a*d-r| ≤ a) :
    dist (point a (Survey.axis d)) (axis r - 0) ≤ a := by
  rw [point_axis,sub_zero,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg ha.le).mpr fun k => ?_
  by_cases hk : k = 0
  · subst k
    simpa only [Pi.sub_apply,axis,Pi.single_eq_same,Real.norm_eq_abs] using hd
  simp only [Pi.sub_apply,axis,Pi.single_eq_of_ne hk,sub_zero,norm_zero]
  exact ha.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
