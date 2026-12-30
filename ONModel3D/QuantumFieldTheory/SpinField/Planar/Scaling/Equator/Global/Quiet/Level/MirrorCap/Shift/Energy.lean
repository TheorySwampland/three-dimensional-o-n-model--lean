module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Slice
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both parts of the source displacement have energy of order the
squared displacement. Dropping the time coordinate controls the thin
strip by the two-dimensional kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open Critical.Rotation (Plane)
open Rigid.Special.Axis.Reading (event)
open scoped ENNReal

variable {Δ s d : ℝ}

def plate (d : ℝ) (p : Plane) := (1 + ‖p‖^2/4)^(-d)

theorem plate_pos (d : ℝ) (p : Plane) : 0 < plate d p := by unfold plate; positivity

theorem plate_measurable (d : ℝ) : Measurable (plate d) := by unfold plate; fun_prop

theorem plate_integrable (hd : 1 < d) : Integrable (plate d) := by
  have hr : (Module.finrank ℝ Plane : ℝ) < 2*d := by
    simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.cast_ofNat]
    linarith
  have he := integrable_rpow_neg_one_add_norm_sq (E := Plane) (μ := volume) hr
  refine (he.const_mul ((1/4:ℝ)^(-d))).mono' (plate_measurable d).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (plate_pos _ _).le,show -(2*d)/2 = -d by ring,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith only [hd])

theorem plate_finite (hΔ : Δ ∈ Ioo (0:ℝ) 1) : flat (2*Δ) (plate (3-Δ)) < ⊤ := by
  have hd : 1 < 3-Δ := by linarith only [hΔ.2]
  refine flat_lt_top (by linarith only [hΔ.1]) (by linarith only [hΔ.2]) (plate_measurable _)
    (plate_integrable hd) (B := 1) (fun p => ?_)
  rw [abs_of_pos (plate_pos _ _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)

theorem strip_energy (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hs : 0 ≤ s) :
    energy Δ (strip (3-Δ) s) ≤ s^2 * (flat (2*Δ) (plate (3-Δ))).toReal := by
  have hm : Measurable (strip (3-Δ) s) :=
    (smooth_weight _).continuous.measurable.indicator
      (measurableSet_Ioc.preimage (measurable_pi_apply 0))
  have hi (p : Plane) : ∫⁻ t : ℝ, ‖strip (3-Δ) s (event.symm (t,p))‖ₑ ≤
      ‖s * plate (3-Δ) p‖ₑ := by
    have he (t : ℝ) : ‖strip (3-Δ) s (event.symm (t,p))‖ₑ ≤
        (Ioc 0 s).indicator (fun _ => ENNReal.ofReal (plate (3-Δ) p)) t := by
      simp only [strip,indicator,mem_preimage,event_symm_zero]
      split
      · rw [Real.eNorm_of_nonneg (weight_pos _ _).le]
        exact ENNReal.ofReal_le_ofReal (weight_event_le (by linarith only [hΔ.2]) t p)
      · rw [eNorm_zero]
    refine (lintegral_mono he).trans_eq ?_
    rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc,sub_zero,
      ← ENNReal.ofReal_mul (plate_pos _ _).le,mul_comm,Real.eNorm_of_nonneg
        (mul_nonneg hs (plate_pos _ _).le)]
  have he := energy_le_flat (m := fun p => s * plate (3-Δ) p) hΔ.1 hm hi
  rw [flat_smul,Real.eNorm_of_nonneg hs,
    ← ENNReal.ofReal_toReal (a := flat (2*Δ) (plate (3-Δ))) (plate_finite hΔ).ne,
    ← ENNReal.ofReal_pow hs,← ENNReal.ofReal_mul (sq_nonneg _)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).mp he

theorem tail_energy (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    energy Δ (tail (3-Δ) s) ≤ (26*s)^2 * energy Δ (Sphere.weight (3-Δ)) := by
  let F := fun x => 26*s * Sphere.weight (3-Δ) x
  have hd : 3-Δ ∈ Icc (0:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  have hh : 0 ≤ 26*s := mul_nonneg (by norm_num) hs.1
  have hi := dominated_integrable (A := 26*s) (F := F) (dimension hΔ)
    (measurable_const.mul (smooth_weight _).continuous.measurable) fun x =>
      (abs_of_nonneg (mul_nonneg hh (weight_pos _ _).le)).le
  refine (energy_mono (fun x => (abs_of_nonneg (tail_range hd hs x).1).trans_le
    (tail_range hd hs x).2) hi).trans_eq ?_
  rw [energy,energy,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by dsimp only [F]; ring)

def budget (Δ : ℝ) :=
  Real.sqrt ((flat (2*Δ) (plate (3-Δ))).toReal + 26^2 * |energy Δ (Sphere.weight (3-Δ))| + 1)

theorem budget_pos (Δ : ℝ) : 0 < budget Δ := by unfold budget; positivity

theorem budget_bound (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) :
    energy Δ (tail (3-Δ) s) < (budget Δ * s)^2 ∧ energy Δ (strip (3-Δ) s) < (budget Δ * s)^2 := by
  rw [mul_pow,budget,Real.sq_sqrt (by positivity)]
  constructor
  · refine (tail_energy hΔ ⟨hs.1.le,hs.2⟩).trans_lt ?_
    rw [mul_pow,mul_right_comm]
    refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hs.1)
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 26^2)).trans_lt
      (by linarith only [ENNReal.toReal_nonneg (a := flat (2*Δ) (plate (3-Δ)))])
  · refine (strip_energy hΔ hs.1.le).trans_lt ?_
    rw [mul_comm (s^2)]
    refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hs.1)
    linarith only [abs_nonneg (energy Δ (Sphere.weight (3-Δ)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
