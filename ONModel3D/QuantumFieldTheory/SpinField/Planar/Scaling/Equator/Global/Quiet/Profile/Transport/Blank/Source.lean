module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Annulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centrally punctured source has its original spatial support, with a
larger Lipschitz bound. Its logarithmic values need no extension hypothesis. -/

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

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

def blankBound (B D K b : ℝ) := D+B*(K/b)

theorem blank_zero (hu : 0 < u) (hx : ‖x‖ ≤ u) (F : Frame) (f : Point 2 → ℝ) :
    F.blank u 0 f x = 0 := by
  simp only [Frame.blank,Pi.sub_apply,Frame.removed,Frame.position_zero,sub_zero,cut_one hu hx,
    mul_one,sub_self]

theorem blank_factor (F : Frame) (f : Point 2 → ℝ) (u : ℝ) (x : Point 2) :
    F.blank u 0 f x = f x * (1-Insertion.cut u x) := by
  rw [Frame.blank,Pi.sub_apply,Frame.removed,Frame.position_zero,sub_zero,mul_sub,mul_one]

theorem Regular.blank_support (h : Regular B D M f ω) (F : Frame) (u : ℝ)
    (x : Point 2) (hx : D ≤ ‖x‖) : F.blank u 0 f x = 0 := by
  rw [blank_factor,h.support x hx,zero_mul]

theorem Regular.blank_slope (h : Regular B D M f ω) (F : Frame)
    (hk : Edge K) (hu : 0 < u) (x y : Point 2) :
    |F.blank u 0 f x - F.blank u 0 f y| ≤ blankBound B D K u * dist x y := by
  have hb := h.source.range y
  have hz : |1-Insertion.cut u x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (cut_mem _ _).2)]
    exact sub_le_self _ (cut_mem _ _).1
  rw [blank_factor,blank_factor,show f x*(1-Insertion.cut u x)-f y*(1-Insertion.cut u y) =
    (f x-f y)*(1-Insertion.cut u x)+f y*(Insertion.cut u y-Insertion.cut u x) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,blankBound,add_mul,mul_assoc B]
  refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hz).trans (h.slope x y)) ?_
  rw [dist_comm x y,dist_eq_norm]
  exact mul_le_mul hb.2 (hk u hu y x) (abs_nonneg _) (hb.1.trans hb.2)

theorem Regular.blank (h : Regular B D M f ω) (F : Frame)
    (hk : Edge K) (hK : 0 < K) (hu : 0 < u) :
    ∃ N, Regular B (blankBound B D K u) N (F.blank u 0 f) ω := by
  have hb := (h.range 0).1.trans (h.range 0).2
  have he : D ≤ blankBound B D K u := le_add_of_nonneg_right (by positivity)
  obtain ⟨C,hc⟩ := (isCompact_closedBall (0:Point 2) (blankBound B D K u + 2)).exists_bound_of_continuousOn
    h.optical.continuous.continuousOn
  refine ⟨2*C,?_,h.optical,(h.source.blank F u 0).range,fun x hx =>
    h.blank_support F u x (he.trans hx),h.blank_slope F hk hu,fun x y =>
      (h.shift x y).trans (mul_le_mul_of_nonneg_right he dist_nonneg),?_⟩
  · rw [show F.blank u 0 f = (fun x => f x*(1-Insertion.cut u x)) from funext (blank_factor F f u)]
    exact h.smooth.mul (contDiff_const.sub ((cut_smooth u).of_le (by simp)))
  intro x hx
  rw [mul_div_cancel_left₀ _ two_ne_zero,← Real.norm_eq_abs]
  exact hc x (by rwa [Metric.mem_closedBall,dist_zero_right])

theorem Regular.blank_holder (h : Regular B D M f ω) (F : Frame)
    (hk : Edge K) (hK : 0 < K) (hu : 0 < u) (hd : 0 ≤ D)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (x y : Point 2) (hxy : dist x y ≤ 1) :
    |F.blank u 0 f x - F.blank u 0 f y| ≤
      (D+B*(1+K)*u^(-s))*dist x y^s := by
  have hb := (h.range 0).1.trans (h.range 0).2
  have he : dist x y ≤ dist x y^s := by
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with he|he
    · rw [← he]; exact rpow_nonneg (by norm_num) _
    exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_ge he hxy hs.2)
  rcases le_total (dist x y) u with hv|hv
  · refine (h.blank_slope F hk hu x y).trans ?_
    rw [blankBound,add_mul,add_mul D,mul_assoc _ (u^(-s)),rpow_neg hu.le,← div_eq_inv_mul,
      ← div_rpow dist_nonneg hu.le,mul_assoc B]
    have hm : dist x y / u ≤ (dist x y / u)^s := by
      rcases eq_or_lt_of_le (div_nonneg dist_nonneg hu.le : 0 ≤ dist x y/u) with he|he
      · rw [← he]; exact rpow_nonneg (by norm_num) _
      exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_ge he
        ((div_le_one hu).mpr hv) hs.2)
    refine add_le_add (mul_le_mul_of_nonneg_left he hd) ?_
    exact (show B*(K/u*dist x y) = B*K*(dist x y/u) by ring).le.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
        hm (by positivity) (by positivity))
  have h₁ := (h.source.blank F u 0).range x
  have h₂ := (h.source.blank F u 0).range y
  have hx : |F.blank u 0 f x - F.blank u 0 f y| ≤ B :=
    abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
  refine hx.trans ?_
  rw [add_mul, mul_assoc _ (u^(-s)),rpow_neg hu.le,← div_eq_inv_mul,← div_rpow dist_nonneg hu.le]
  refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
    (le_mul_of_one_le_right (by positivity) (one_le_rpow ((one_le_div hu).mpr hv) hs.1.le)))
  exact le_mul_of_one_le_right hb (le_add_of_nonneg_right hK.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
