module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path

/-! Telescope inside the smallest lattice cube about the initial site
which contains the terminal site. In physical coordinates this uses
only twice the distance between the two sites. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open PhaseDiagram.Decay.Tensor (point point_sub)
open PhaseDiagram.Decay.Chain (site_norm norm_point_sub)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)
open QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement (steps steps_le before)
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)

variable {A t : ℝ} {u v : Site} {R : ℕ}

private theorem path (g : Site → ℝ) (hA : 0 ≤ A) (k : ℕ)
    (h : ∀ w ∈ box k, ∀ d, |delta d g (u+w)| ≤ A) (hv : v-u ∈ box k) :
    |g v - g u| ≤ 3 * (k:ℝ) * A := by
  have aux (n : ℕ) (w : Site) (hw : w ∈ box k) (hn : steps w = n) :
      |g (u+w) - g u| ≤ n*A := by
    induction n generalizing w with
    | zero =>
      by_cases hz : w = 0
      · simp [hz]
      obtain ⟨_,_,ht,_⟩ := before hw hz
      omega
    | succ n ih =>
      by_cases hz : w = 0
      · rw [hz,add_zero,sub_self,abs_zero]
        positivity
      obtain ⟨y,hy,he,d,hd⟩ := before hw hz
      have hi := ih y hy (by omega)
      have hj : |g (u+w) - g (u+y)| ≤ A := by
        rcases hd with h'|h'
        · rw [← h',← add_assoc]
          exact h y hy d
        · rw [← h',← add_assoc,abs_sub_comm]
          exact h w hw d
      refine (abs_sub_le _ (g (u+y)) _).trans ((add_le_add hj hi).trans_eq ?_)
      push_cast
      ring
  have hu := aux _ _ hv rfl
  rw [add_sub_cancel] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast steps_le hv) hA)

theorem variation (hR : 1 ≤ R) (g : Site → ℝ) (hA : 0 ≤ A)
    (hv : dist (point R v) (point R u) ≤ t)
    (h : ∀ w, dist (point R w) (point R u) ≤ 2*t → ∀ d, |delta d g w| ≤ A) :
    |g v - g u| ≤ 3 * (t*R) * A := by
  obtain ⟨j,hj⟩ := exists_dist_eq_coord v u
  let k := ((v-u) j).natAbs
  have he : ‖v-u‖ = (k:ℝ) := by
    rw [← dist_eq_norm,hj,← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs, Int.cast_natCast]
    rfl
  have hk : (k:ℝ) ≤ t * R := by
    rw [← he]
    exact site_norm hR (by rw [point_sub,← dist_eq_norm]; exact hv)
  refine le_trans (path g hA k ?_ (mem_box_norm.mpr he.le))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hA)
  intro w hw
  apply h
  rw [dist_eq_norm,← mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hR : (0:ℝ) < R),mul_assoc]
  refine (norm_point_sub hR _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [dist_eq_norm,add_sub_cancel_left]
  exact (mem_box_norm.mp hw).trans hk

/-- The first difference is estimated only on the original lattice. -/
theorem vary (hR : 1 ≤ R) (g : Site → ℝ) (hC : 0 ≤ A)
    (hv : dist (point R v) (point R u) ≤ t)
    (h : ∀ w, dist (point R w) (point R u) ≤ 2*t → ∀ d, |delta d g w| ≤ A/R) :
    |g v - g u| ≤ 3 * t * A := by
  have hp : (0:ℝ) < R := Nat.cast_pos.mpr hR
  refine (variation hR g (by positivity) hv h).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
