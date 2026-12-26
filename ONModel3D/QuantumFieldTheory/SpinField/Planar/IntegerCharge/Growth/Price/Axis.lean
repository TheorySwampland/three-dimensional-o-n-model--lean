module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Definition

/-! Sample the two-point function along the first axis. Monotonicity
passes to each dyadic tail, while normalization at radius one uses
the selected set of calibrated indices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter NonGaussian Scaling QFTInfra.Foundation
open Harmonic.Spatial (point unit_pos)
open Harmonic.Magnetic (mesh)
open Scaling.Collision (cell tendsto_rounded)
open Scaling.Collision.Pole (tip tip_coord tip_ne_zero)
open Scaling.Collision.Ring (reach spinUnit link)
open Scaling.FirstZero.Return (Tail)
open Scaling.FirstZero.Orbit (reading_comm mesh_tendsto)
open scoped Topology

variable {ν : History.State} {r t : ℝ}

theorem axial_limit (A : Sample.Family ν) (U : Tail) (hr : 0 < r) :
    Tendsto (fun n => spinUnit A.z n ^ 2 * Threshold.axial ν (reach n r))
      (U.val : Filter ℕ) (𝓝 (profile A U r)) := by
  have hx : r • tip ≠ 0 := smul_ne_zero hr.ne' tip_ne_zero
  have ha (n : ℕ) : cell (mesh n) (r • tip) = Pi.single 0 (reach n r : ℤ) := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp only [cell, Pi.smul_apply, tip_coord, ite_true, smul_eq_mul, mul_one,
        Pi.single_eq_same, reach]
      exact (Int.natCast_floor_eq_floor (div_nonneg hr.le (unit_pos n).le)).symm
    simp [cell, tip_coord, hj]
  have hz (n : ℕ) : point n 0 = 0 := by funext j; simp [Harmonic.Spatial.point_apply]
  have ht := Sample.point (A.sample U) hx (v := id) tendsto_id
    (i := fun n => cell (mesh n) (r • tip)) (j := fun _ => 0)
    ((tendsto_rounded _).comp (mesh_tendsto U))
    (tendsto_const_nhds.congr fun n => (hz n).symm)
  rw [profile, Sample.radial, reading_comm]
  simpa only [link, id_eq, ha, sub_zero, Threshold.axial] using ht

theorem profile_anti (A : Sample.Family ν) (U : Tail) (hr : 0 < r) (hrt : r ≤ t) :
    profile A U t ≤ profile A U r := by
  apply le_of_tendsto_of_tendsto' (axial_limit A U (hr.trans_le hrt)) (axial_limit A U hr)
  intro n
  exact mul_le_mul_of_nonneg_left (Threshold.axial_antitone A.calibrate.free
    (Nat.floor_mono (div_le_div_of_nonneg_right hrt (unit_pos n).le))) (sq_nonneg _)

theorem profile_one (A : Sample.Family ν) {U : Tail} (he : A.E ∈ U.val) :
    profile A U 1 = 1 := by
  rw [profile, Sample.radial, one_smul]
  exact Sample.one A.calibrate (A.sample U) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
