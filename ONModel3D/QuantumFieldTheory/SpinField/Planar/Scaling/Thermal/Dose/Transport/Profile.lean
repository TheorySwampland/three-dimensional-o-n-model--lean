module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Power

/-! Thermal and magnetic root factors in the original units. They
are frozen at the macroscopic radius R, while the infinitesimal
temperature change always uses the true thermal denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest MeasureTheory NonGaussian
open NonGaussian.Threshold (boxDensity boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R m l : ℕ}
  {a C : ℝ}

def magnet (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : ℕ) : ℝ :=
  Real.sqrt (boxDensity ν l)

theorem magnet_pos (hν : IsFreeBoundaryState betaChi ν) (hl : 0 < l) :
    0 < magnet ν l := Real.sqrt_pos.mpr (boxDensity_pos hν hl)

theorem magnet_sq (hν : IsFreeBoundaryState betaChi ν) (hl : 0 < l) :
    magnet ν l ^ 2 = boxDensity ν l := Real.sq_sqrt (boxDensity_pos hν hl).le

def hot (ν : ProbabilityMeasure (SpinConfiguration 2)) (R l : ℕ) : ℝ :=
  Unit.p ν (min l R) / Unit.p ν R

def spin (ν : ProbabilityMeasure (SpinConfiguration 2)) (R l : ℕ) : ℝ :=
  magnet ν (min l R) / magnet ν R

def price (ν : ProbabilityMeasure (SpinConfiguration 2)) (R l j : ℕ) : ℝ :=
  signal (hot ν R l) (spin ν R l) j

theorem hot_pos (hν : IsFreeBoundaryState betaChi ν) (R l : ℕ) : 0 < hot ν R l :=
  div_pos (Unit.p_pos hν _) (Unit.p_pos hν _)

theorem spin_pos (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hl : 0 < l) :
    0 < spin ν R l := div_pos (magnet_pos hν (lt_min hl hR)) (magnet_pos hν hR)

theorem price_pos (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hl : 0 < l)
    (j : ℕ) : 0 < price ν R l j :=
  signal_pos (hot_pos hν ..) (spin_pos hν hR hl) j

theorem mark_one_le (ha : 0 ≤ a) (R : ℕ) (d : ℝ) : 1 ≤ mark R a d :=
  Real.one_le_exp_iff.mpr (mul_nonneg ha (height_nonneg ..))

theorem mark_rpow (hl : 0 < l) (hm : l ≤ m) (a : ℝ) :
    mark m a l = ((m : ℝ)/l)^a := by
  have h1 := (one_le_div (Nat.cast_pos.mpr hl : (0 : ℝ) < l)).mpr (Nat.cast_le.mpr hm)
  rw [mark,height,max_eq_right (Real.log_nonneg h1),
    Real.rpow_def_of_pos (zero_lt_one.trans_le h1),mul_comm]

theorem mark_left (ha : 0 ≤ a) (hl : 0 < l) (hm : l ≤ m) (hR : 0 < R) :
    mark l a R ≤ mark m a R := by
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) ha
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))

/-- Uniform two-scale estimates, with the magnetic factor squared. -/
structure Control (ν : ProbabilityMeasure (SpinConfiguration 2)) (a C : ℝ) : Prop where
  one : 1 ≤ C
  heat : ∀ l m, 0 < l → l ≤ m → Unit.p ν l ≤ C * mark m a l * Unit.p ν m
  field : ∀ l m, 0 < l → l ≤ m → boxDensity ν l ≤ C * mark m a l * boxDensity ν m

theorem Control.cover (h : Control ν a C) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) (hR : 0 < R) (hl : 0 < l) :
    hot ν R l ≤ C * mark R a l ∧ spin ν R l ^ 2 ≤ C * mark R a l := by
  have h1 := one_le_mul_of_one_le_of_one_le h.one (mark_one_le ha R l)
  rw [hot,spin,div_pow,magnet_sq hν (lt_min hl hR),magnet_sq hν hR]
  rcases le_total l R with hr | hr
  · rw [min_eq_left hr, div_le_iff₀ (Unit.p_pos hν _),div_le_iff₀ (boxDensity_pos hν hR)]
    exact ⟨h.heat _ _ hl hr,h.field _ _ hl hr⟩
  · rw [min_eq_right hr, div_self (Unit.p_pos hν _).ne',div_self (boxDensity_pos hν hR).ne']
    exact ⟨h1,h1⟩

theorem Control.bound (h : Control ν a C) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ a) (hR : 0 < R) (hl : 0 < l) (j : ℕ) :
    price ν R l j ≤ C * mark R a l :=
  signal_le (h.cover hν ha hR hl).1 (h.cover hν ha hR hl).2
    (one_le_mul_of_one_le_of_one_le h.one (mark_one_le ha R l)) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
