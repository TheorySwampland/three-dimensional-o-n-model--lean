module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Bench
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform volume estimates for the two lattice sums. The cell volume cancels
the number of lattice sites, regardless of the time coordinate of the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}

open Equator.Quiet.Profile.Insertion (cut cut_mem cut_zero cut_one)
open Source.Insertion (coefficient)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {L d : ℝ}

theorem volume (ht : 0 ≤ F.t) (hL : 1 ≤ L) :
    ((box (F.extent L)).card:ℝ) * ((exp F.t)^3)⁻¹ ≤ (19*L)^3 := by
  rw [box_card,← div_eq_mul_inv,div_le_iff₀ (by positivity),← mul_pow,Frame.extent]
  push_cast
  have h₁ := one_le_mul_of_one_le_of_one_le hL (one_le_exp ht)
  have hp := zero_le_one.trans hL
  have hm := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(L*exp F.t))
  apply pow_le_pow_left₀ (by positivity)
  linarith only [h₁,hm]

theorem clip_volume (ht : 0 ≤ F.t) (hL : 1 ≤ L) (hl : Power X 1 L) :
    Power X 8 (∑ z ∈ box (F.extent L), |F.clip L z|) := by
  have hu := ((Power.const hl.large (by norm_num) (by norm_num) :
    Power X 1 19).mul hl).pow 3
  refine hu.weaken (show 2*3 ≤ 8 by decide) |>.mono
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ?_
  refine (Finset.sum_le_sum (g := fun _ => ((exp F.t)^3)⁻¹) (fun z _ => ?_)).trans ?_
  · rw [Frame.clip,abs_mul,abs_of_nonneg (cut_mem _ _).1,
      abs_of_pos (by positivity : 0 < ((exp F.t)^3)⁻¹)]
    exact mul_le_of_le_one_left (by positivity) (cut_mem _ _).2
  rw [Finset.sum_const,nsmul_eq_mul]
  exact volume ht hL

theorem moment_volume (ht : 0 ≤ F.t) (hL : 1 ≤ L) (hl : Power X 1 L) (d : ℝ) (i : Fin 3) :
    Power X 8 (∑ z ∈ box (F.extent L), |coefficient F d L i z|) := by
  have hu := ((Power.const hl.large (by norm_num) (by norm_num) :
    Power X 1 19).mul hl).pow 3
  have hp := zero_lt_one.trans_le hL
  refine (hu.mul ((Power.const hl.large (by norm_num) (by norm_num) :
    Power X 1 4).mul hl)).mono (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ?_
  refine (Finset.sum_le_sum (g := fun _ => ((exp F.t)^3)⁻¹ * (4*L))
    (fun z _ => ?_)).trans ?_
  · rw [Source.Insertion.coefficient]
    rcases le_or_gt (4*L) ‖F.position z‖ with hx|hx
    · rw [cut_zero hp hx,mul_zero,zero_mul,zero_mul,abs_zero]
      positivity
    have h₁ := cut_mem L (F.position z)
    have h₂ := cut_mem d (F.position z)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) h₁.1) (sub_nonneg.mpr h₂.2))]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · exact (mul_le_of_le_one_right (mul_nonneg (by positivity) h₁.1)
        (sub_le_self _ h₂.1)).trans (mul_le_of_le_one_right (by positivity) h₁.2)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hx.le
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (volume ht hL) (by positivity)

theorem apart {i : Fin 3} (hr : 0 < r) (hd : 20*r ≤ d)
    (hz : coefficient F d L i z ≠ 0) : 20*r ≤ dist (F.position 0) (F.position z) := by
  rw [Frame.position_zero,dist_zero_left]
  refine hd.trans (le_of_not_gt fun he => hz ?_)
  simp only [Source.Insertion.coefficient,cut_one (by linarith only [hr,hd] : 0 < d) he.le,
    sub_self,mul_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
