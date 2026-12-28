module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Scale
import Mathlib.Tactic.FieldSimp

/-! The factor from the field radius is the same for each starting
site and each time mark. It cancels the normalization of the cap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian.Relative (block)
open Scaling.Thermal.Length.Source (table)
open Twist.Row.Jump (tile)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)
    (P : Site → V) {q : V → ℝ} {u f C D : ℝ} {N : ℕ} {z : Site}

theorem scaled_cap {A : Finset Site} (hq : 0 ≤ q) (hu : 0 < u)
    (hfull : ∀ i ∈ A, q (P i) = 1)
    (hcap : ∀ i ∈ A, NonGaussian.Bridge.response R.graph (table q u) (some (P i)) none ≤ f) :
    ∀ i ∈ A, (Mark.scaled R q u).moment (P i) 1 ≤ f / Real.sqrt u := by
  intro i hi
  rw [le_div_iff₀' (Real.sqrt_pos.mpr hu),← Mark.scaled_mass R hq hu.le _ (hfull i hi)]
  exact hcap i hi

theorem scaled_sum (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (hfull : ∀ i ∈ tile (2^N) z, q (P i) = 1)
    (h : ∀ y ∈ tile (2^N) z, ∀ o : Site, block o N ⊆ tile (2^N) z →
      (∑ i ∈ block o N, Mark.fromSite (Mark.scaled R q u) (P y) (Trail.time (P i))) ≤
        C * (f / Real.sqrt u) * D) :
    (∑ i ∈ tile (2^N) z, ∑ y ∈ tile (2^N) z,
      point R.graph (table q u) (some (P y)) none (some (P i))) ≤
        343*C*f*((tile (2^N) z).card:ℝ)*D := by
  have hs := Real.sqrt_pos.mpr hu
  let A := tile (2^N) z
  have he (y) (hy : y ∈ A) : (∑ i ∈ A,
      point R.graph (table q u) (some (P y)) none (some (P i))) ≤ 343*C*f*D := by
    have ht := tile_sum (g := fun i => Mark.fromSite (Mark.scaled R q u) (P y) (Trail.time (P i)))
      (fun i => Mark.fromSite_nonneg _ _ (Trail.time_nonneg _)) (h y hy)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ht hs.le).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi =>
        Mark.scaled_point R hq hq' hu hu' _ _ (hfull y hy) (hfull i hi)
    field_simp
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum he).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold A
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
