module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Difference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A mixed finite difference, measured at the physical mesh twice,
controls the price of rounding the center of a stress window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

def Mixed (K : ℝ) := ∀ u > (0:ℝ), ∀ x y h : Point 2,
  |(Insertion.cut u (x+h)-Insertion.cut u x)-(Insertion.cut u (y+h)-Insertion.cut u y)| ≤ K/u^2 * ‖h‖ * ‖x-y‖

theorem mixed_cut : ∃ K > (0:ℝ), Mixed K := by
  have hs := cut_smooth 1
  have hf := hs.differentiable (by simp)
  have hc := (cut_compact one_pos).fderiv ℝ
  have he := hs.fderiv_right (m := 1) (by simp)
  obtain ⟨L,hL⟩ := he.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  let K : ℝ := max 1 L
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hd (h x : Point 2) :
      HasFDerivAt (fun y => Insertion.cut 1 (y+h)-Insertion.cut 1 y)
        (fderiv ℝ (Insertion.cut 1) (x+h)-fderiv ℝ (Insertion.cut 1) x) x :=
    by
      have ht : HasFDerivAt (Insertion.cut 1) (fderiv ℝ (Insertion.cut 1) (x+h)) (x+h) :=
        (hf (x+h)).hasFDerivAt
      have hg := ht.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const h)
      exact hg.sub (hf x).hasFDerivAt
  have hb (h x : Point 2) :
      ‖fderiv ℝ (fun y => Insertion.cut 1 (y+h)-Insertion.cut 1 y) x‖ ≤ K*‖h‖ := by
    rw [(hd h x).fderiv]
    have ht := hL.norm_sub_le (x+h) x
    rw [add_sub_cancel_left] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  refine ⟨K,hk,fun u hu x y h => ?_⟩
  have ht := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (hd (u⁻¹ • h) p).differentiableAt) (fun p _ => hb _ p)
    (mem_univ (u⁻¹ • y)) (mem_univ (u⁻¹ • x))
  simp only [cut_scale hu,smul_add,← Real.norm_eq_abs]
  refine ht.trans_eq ?_
  rw [← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
  ring

def cutStep (u : ℝ) (x y : Point 2) := Insertion.cut u (x+y)-Insertion.cut u x

theorem cutStep_le (h : Edge K) (hk : 0 < K) (hu : 0 < u) (x : Point 2) (hy : ‖y‖ ≤ e) :
    |cutStep u x y| ≤ K/u*e := by
  have ht := h u hu (x+y) x
  rw [add_sub_cancel_left] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hy (by positivity))

theorem mixed_le (h : Mixed K) (hk : 0 < K) (hu : 0 < u) (he : ‖x-y‖ ≤ e) (hp : ‖p‖ ≤ e) :
    |cutStep u x p-cutStep u y p| ≤ K/u^2*e*e :=
  (h u hu x y p).trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) he
    (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg p).trans hp)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
