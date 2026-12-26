module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! A smaller cube around the returning direction fits in the whole
shell after rounding both centers. Its relative number of lattice
sites is bounded below independently of the shell radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell

open Collision Filter QFTInfra.Foundation
open Collision.Ring (cube avg cube_card_lower cube_card_upper cube_card_pos)
open NonGaussian.Harmonic.Spatial (point index unit unit_pos unit_zero)
open Lower (zone)
open Pole (tip)

variable {θ : Point 2} {r σ : ℝ}

theorem cube_inside (Δ : ℝ) (ht : dist θ tip < 1/128) (hr : 0 < r)
    (hs : 0 < σ) (hs' : σ ≤ 1/128) :
    ∀ᶠ n : ℕ in atTop, cube n (r • θ) (r*σ) ⊆ (zone Δ r).sites n := by
  have htip : dist (r • θ) (r • tip) ≤ r * (1/128) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ht.le hr.le
  filter_upwards [Ring.cube_near (mul_pos hr hs),
    (unit_zero tendsto_id).eventually_le_const (by positivity : 0 < r/128)] with n hn hu i hi
  change i ∈ cube n (0 + r • tip) (r/16)
  rw [zero_add, Ring.mem_cube_iff, Ring.mem_box_reach_iff (by positivity : 0 ≤ r/16)]
  have hx : dist (point n (index n (r • tip))) (r • tip) ≤ unit n :=
    rounded_dist ⟨_, unit_pos n⟩ _
  refine (dist_triangle_right _ _ (r • tip)).trans ?_
  refine (add_le_add ((dist_triangle _ (r • θ) _).trans (add_le_add (hn _ _ hi) htip))
    (hx.trans hu)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs' hr.le, hr]

theorem portion (Δ : ℝ) (θ : Point 2) (hr : 0 < r) (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, σ^3 * ((zone Δ r).sites n).card ≤
      ((cube n (r • θ) (r*σ)).card : ℝ) := by
  filter_upwards [cube_card_upper (by positivity : 0 < r/16)] with n hn
  have ht : unit n ^ 3 * ((zone Δ r).sites n).card ≤ r^3 := by
    refine (hn (zone Δ r).center).trans ?_
    linarith only [pow_pos hr 3]
  apply le_of_mul_le_mul_left _ (pow_pos (unit_pos n) 3)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_comm, ← mul_pow]
  exact cube_card_lower (mul_pos hr hs) _ _

theorem avg_strict {n : ℕ} {x : Point 2} {B : Finset Site} {F : Site → ℝ} {M κ ρ : ℝ}
    (hk : 0 < κ) (hB : B ⊆ cube n x r) (hc : ρ * (cube n x r).card ≤ (B.card : ℝ))
    (hF : ∀ i ∈ cube n x r, F i ≤ M) (hG : ∀ i ∈ B, F i ≤ M - κ) :
    avg n x r F ≤ M - ρ * κ := by
  have hu : (B.card : ℝ) * κ ≤ ∑ i ∈ cube n x r, (M - F i) := by
    calc
      _ = ∑ _i ∈ B, κ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ B, (M - F i) :=
        Finset.sum_le_sum fun i hi => le_sub_comm.mpr (hG i hi)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB fun i hi _ => sub_nonneg.mpr (hF i hi)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hu
  rw [avg, div_le_iff₀ (Nat.cast_pos.mpr (cube_card_pos ..))]
  linarith only [(mul_le_mul_of_nonneg_right hc hk.le).trans hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell
