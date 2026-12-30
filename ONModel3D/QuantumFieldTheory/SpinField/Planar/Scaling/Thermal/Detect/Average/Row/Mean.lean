module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Prediction.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Transport

/-! An aligned wall at distance at least l from the window contributes
at most its amplitude times the calibrated magnetic unit, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)
open NonGaussian.Threshold (axial boxSum_pos)
open Trial.Magnetic (Tag)
open Thermal.Dose (arm arm_antitone arm_translate)

variable {ν : Scale.State} {α C E F γ : ℝ} {V : Finset Site} {l s : ℕ}
    {x : Site} {j j₀ : Trial.Magnetic.Tag}

theorem mean_nonneg (a : Bridge.Calibration β ν E F γ) (l : ℕ) (j : Trial.Magnetic.Tag) :
    0 ≤ mean ν E l j :=
  mul_nonneg (abs_nonneg _) (mul_nonneg (zero_le_one.trans a.one)
    (Prediction.magnetic_pos a.free _).le)

theorem selected_nonneg (a : Bridge.Calibration β ν E F γ) (l s : ℕ) (j₀ j : Trial.Magnetic.Tag) :
    0 ≤ selected ν E l s j₀ j :=
  ite_nonneg (mean_nonneg a _ _) (mean_nonneg a _ _)

variable [Coupling β] in
theorem aligned (a : Bridge.Calibration β ν E F γ) (hmass : (l:ℝ) * Thermal.m β ≤ 1)
    (hx : move x (box l) ⊆ V) :
    (∫ σ, (σ x).val 0 ∂(updateLaw β V XY.aligned).toMeasure) ≤
      E * Prediction.magnetic ν l := by
  have h : x ∈ move x (box l) :=
    Prediction.gap_le.mp ((Prediction.gap_self x).le.trans (Nat.zero_le l))
  refine le_trans ?_ ((Dose.arm_antitone (coupling_pos β).le hx h).trans
    ((Dose.arm_translate β (box l) x).le.trans (a.upper l hmass)))
  simp only [Dose.arm,XY.plusLaw,XY.inner_eq,XY.point_axis,div_one,NonGaussian.Residence.re_point]
  exact le_rfl

variable [Coupling β] in
theorem mean_bound (a : Bridge.Calibration β ν E F γ)
    (hmass : (l:ℝ) * Thermal.m β ≤ 1) (h : ∀ x ∈ j.2.1, move x (box l) ⊆ V) :
    |j.2.2| / j.2.1.card *
      (∑ x ∈ j.2.1, ∫ σ, (σ x).val 0 ∂(updateLaw β V XY.aligned).toMeasure) ≤
        mean ν E l j := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => aligned a hmass (h x hx))
    (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  rcases eq_or_ne (j.2.1.card:ℝ) 0 with hz|hz
  · rw [hz,zero_mul,mul_zero]
    exact mean_nonneg a l j
  rw [← mul_assoc,div_mul_cancel₀ _ hz]
  exact le_rfl

theorem mean_square (g : Scale.Growth β ν α C T) (E : ℝ) (hl : 1 ≤ l) (hT : l ≤ T)
    (j : Trial.Magnetic.Tag) :
    mean ν E l j ^ 2 ≤ E^2 * C * (j.2.2^2 * NonGaussian.Threshold.axial ν l) := by
  have hv : Prediction.magnetic ν l ^ 2 ≤ C * NonGaussian.Threshold.axial ν l := by
    rw [Prediction.magnetic_sq g.free]
    refine le_trans ?_ (g.density l hl hT).2
    exact div_le_div_of_nonneg_left (Row.boxSum_pos g.free _).le
      (by have : 0 < (l:ℝ) := Nat.cast_pos.mpr hl; positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _)
  rw [mean,mul_pow,sq_abs,mul_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (sq_nonneg E))
    (sq_nonneg j.2.2)).trans_eq (by ring)

end

section

variable {β : ℝ} {T : ℕ}

open NonGaussian Threshold

variable {ν : Scale.State} {α C : ℝ}

theorem regular (a : Scale.Growth β ν α C T) (R : ℕ) (hT : R ≤ T) :
    Charge.Regular (boxSum ν) (3/2+2*α) (C^4) R := by
  intro r hr hR
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have hc := a.constant_pos
  have hh := (div_le_iff₀ (Row.axial_pos a.free _)).mp (a.magnetic_upper hr hR hT)
  have he : ((r:ℝ)/R)^(3/2+2*α) =
      ((r:ℝ)/R)^3 * ((R:ℝ)/r)^(3/2-2*α) := by
    rw [show (3:ℝ)/2+2*α = 3-(3/2-2*α) by ring,
      Real.rpow_sub (by positivity),Real.rpow_ofNat,div_eq_mul_inv _ (((r:ℝ)/R)^(3/2-2*α)),
      ← Real.inv_rpow (by positivity),inv_div]
  have hp := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (r:ℝ)^3)
  refine (a.volume hr (hR.trans hT)).2.trans ((mul_le_mul_of_nonneg_left hp hc.le).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.volume (hr.trans hR) hT).1
    (by positivity : 0 ≤ C^3 * ((r:ℝ)/R)^(3/2+2*α)) |>.trans_eq (by ring))
  rw [he]
  exact le_of_eq (by field_simp)

theorem bubble (ha : 0 < α) (hC : 1 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ ∀ (β : ℝ) (ν : Scale.State) (T : ℕ), Scale.Growth β ν α C T →
      ∀ d : ℕ, 1 ≤ d → d ≤ T →
      (∑ x ∈ box d, twoPoint ν x ^ 2) ≤ H * (d:ℝ)^3 * Threshold.axial ν d ^ 2 := by
  have hc := zero_lt_one.trans_le hC
  obtain ⟨L,hL,hb⟩ := Infrared.White.bubble_le (mul_pos zero_lt_two ha) (pow_pos hc 4)
  refine ⟨L*C^2,by positivity,?_⟩
  intro β ν T a d hd hT
  have hv := pow_le_pow_left₀ (Row.boxSum_pos a.free d).le (a.volume hd hT).2 2
  have hx : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  refine (hb a.free.active d hd (regular a d hT)).trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv (by positivity)) hL.le).trans_eq ?_)
  field_simp

end

section

variable {β : ℝ} {T : ℕ}

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint)
open NonGaussian.Threshold (twoPoint_nonneg)
open Trial.Magnetic (Tag)
open Thermal.Dose (pair)

variable {ν : Scale.State}

theorem pair_eq (hν : Row β ν) (x y : Site) :
    Dose.pair ν x y = NonGaussian.twoPoint ν (y-x) :=
  integral_spin_inner_eq hν.stationary x y

theorem nonneg (hν : Row β ν) (j k : Trial.Magnetic.Tag) : 0 ≤ B ν j k := by
  unfold B
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    (hν.twoPoint_nonneg _).trans_eq (pair_eq hν _ _).symm)

end

section

variable {β : ℝ} {T : ℕ}

open Finset NonGaussian Threshold StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.Displacement.Report.White (translated_square)
open Thermal.Dose (pair)

variable {ν : Scale.State} {α C K : ℝ}

/-- A square-sum estimate at a single tested radius. -/
def SquareAt (ν : Scale.State) (K : ℝ) (d : ℕ) : Prop :=
  ∀ V : Finset Site, V.card ≤ d^3 → ∀ x,
    (∑ y ∈ V, Dose.pair ν x y ^ 2) ≤ K * (d:ℝ)^3 * Threshold.axial ν d ^ 2

theorem square (ha : 0 < α) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : ℝ) (ν : Scale.State) (T : ℕ), Scale.Growth β ν α C T →
      ∀ d : ℕ, 1 ≤ d → d ≤ T → SquareAt ν K d := by
  obtain ⟨H,hH,hb⟩ := bubble ha hC
  refine ⟨H+1,by positivity,?_⟩
  intro β ν T a d hd hT V hV x
  simp only [pair_eq a.free]
  rw [← sum_filter_add_sum_filter_not V (fun y => y-x ∈ box d),add_mul,add_mul]
  refine add_le_add ((Stress.Fixed.Construction.Displacement.Report.White.translated_square ν (fun _ hy => (mem_filter.mp hy).2)).trans
    (hb β ν T a d hd hT)) ?_
  let S := V.filter fun y => y-x ∉ box d
  have hc : (S.card : ℝ) ≤ 1*(d:ℝ)^3 := by
    rw [one_mul]
    exact_mod_cast ((card_filter_le V _).trans hV : S.card ≤ d^3)
  have he (y) (hy : y ∈ S) : twoPoint ν (y-x)^2 ≤ Threshold.axial ν d^2 :=
    pow_le_pow_left₀ (Row.twoPoint_nonneg a.free _) (Row.twoPoint_le_axial_of_notMem a.free
      (mem_filter.mp hy).2) 2
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row
end
