module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Magnetic norms for the untruncated trial at any row below its cutoff.
The axial reading is measured using the wall response on the same row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open NonGaussian (twoPoint boxSum)
open NonGaussian.Threshold (axial boxDensity)
open Thermal.Dose (pair)
open Length (in_band)
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open scoped InnerProductSpace

variable {r l d : ℕ} {o : Site}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α C : ℝ}

theorem volume (a : Power.Row ν α C d) (hr : 1 ≤ r) (hrd : r ≤ d) :
    (r:ℝ)^3 * axial ν r ≤ C * boxSum ν r ∧
      boxSum ν r ≤ C * ((r:ℝ)^3 * axial ν r) := by
  obtain ⟨hl,hu⟩ := a.density r hr hrd
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [boxDensity,← mul_div_assoc,le_div_iff₀ (by positivity)] at hl
  rw [boxDensity,div_le_iff₀ (by positivity)] at hu
  rw [mul_comm _ (axial ν r),← mul_assoc]
  exact ⟨hl,hu⟩


theorem leg_pos {ν : ProbabilityMeasure (SpinConfiguration 2)} (hn : Length.Return.Active ν)
    (r : ℕ) : 0 < leg ν r := Real.sqrt_pos.mpr (hn.axial_pos r)

theorem leg_sq {ν : ProbabilityMeasure (SpinConfiguration 2)} (hn : Length.Return.Active ν)
    (r : ℕ) : leg ν r ^ 2 = axial ν r := Real.sq_sqrt (hn.axial_nonneg r)

theorem pair_square {F : Finset Site} (hn : Length.Return.Active ν)
    (hs : ∀ x ∈ F, ∀ y ∈ F, y - x ∈ box l) (a : ℝ) :
    (∫ σ, ‖reading F a σ‖ ^ 2 ∂ν.toMeasure) ≤ a ^ 2 * boxSum ν l / F.card := by
  have hp : PairBound ν ν F := fun x _ y _ =>
    (integral_spin_inner_eq hn.regular.reflection.stationary x y).le
  have hr (x : Site) (hx : x ∈ F) : ∑ y ∈ F, Thermal.Dose.pair ν x y ≤ boxSum ν l := by
    refine Finset.sum_le_sum_of_injOn (fun y => y - x)
      (fun _ _ _ _ e => sub_left_inj.mp e) ?_ (hp x hx) (fun _ _ _ => hn.twoPoint_nonneg _)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hs x hx y hy
  rw [reading_square]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hr) (sq_nonneg _)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  rcases eq_or_ne (F.card : ℝ) 0 with hz | hz
  · simp [hz]
  field_simp


variable {β : Length.Band}

theorem eight_leg (a : Power.Row (XY.freeState β) α C d) (hr : 1 ≤ r) (h₈ : 8*r ≤ d) :
    leg (XY.freeState β) r ≤ 32 * C * leg (XY.freeState β) (8 * r) := by
  have hC := zero_lt_one.trans_le a.constant
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrd : r ≤ d := by omega
  have h := (volume a hr hrd).1.trans (mul_le_mul_of_nonneg_left
    ((Length.mono (in_band β.property) (show r ≤ 8 * r by omega)).trans (volume a (by omega) h₈).2) hC.le)
  have he := leg_pos a.free (8 * r)
  apply le_of_sq_le_sq _ (by positivity)
  rw [leg_sq a.free, mul_pow, leg_sq a.free]
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity)
  push_cast
  have ha := a.free.axial_nonneg (8 * r)
  nlinarith only [show 0 ≤ C ^ 2 * (r : ℝ) ^ 3 * axial (XY.freeState β) (8 * r) by positivity]

theorem trial_square (a : Power.Row (XY.freeState β) α C d) (hl : 1 ≤ l)
    (hld : l ≤ d) (ω : ℝ) :
    (∫ σ, ‖reading (offset o l) (ω / leg (XY.freeState β) l) σ‖ ^ 2 ∂(XY.freeState β).toMeasure) ≤
      4096 * C * ω ^ 2 := by
  have hC := zero_lt_one.trans_le a.constant
  have hL := leg_pos a.free l
  have hn : (0 : ℝ) < (offset o l).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (offset_nonempty _ _))
  refine (pair_square a.free (fun _ hx _ hy => offset_sub hx hy) _).trans ?_
  rw [div_le_iff₀ hn]
  refine (mul_le_mul_of_nonneg_left (volume a hl hld).2 (sq_nonneg _)).trans ?_
  rw [← leg_sq a.free]
  calc
    _ = C * ω ^ 2 * (l : ℝ) ^ 3 := by field_simp
    _ ≤ C * ω ^ 2 * (4096 * ((offset o l).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (offset_card_real o l) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe
