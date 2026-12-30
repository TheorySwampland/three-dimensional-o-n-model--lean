module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Thinning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Sample the first failed level of a single block, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ} {T : ℕ}

open Finset MeasureTheory Scale
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {i : ℕ}

abbrev StopIndex := Fin (t.f + 1)

def survival (i : ℕ) := survive t.α (step t.J) (Q ν t.r N) (D ν t.r N) N i

def continuation (i : ℕ) := keep t.α (step t.J) (Q ν t.r N) (D ν t.r N) N (t.height i)

def stopWeight (i : ℕ) :=
  if i < t.f then exitMass t.α (step t.J) (Q ν t.r N) (D ν t.r N) N i else t.survival t.f

theorem stopWeight_pos (i : ℕ) : 0 < t.stopWeight i := by
  unfold stopWeight
  split
  · exact t.stop.exit_pos t.resolution.large ‹_›
  · exact survive_pos t.size.base ..

theorem survival_pos (i : ℕ) : 0 < t.survival i := survive_pos t.size.base ..

theorem survival_next (i : ℕ) : t.survival (i+1) = t.survival i * t.continuation i :=
  survive_succ t.size.base ..

theorem stopWeight_eq (hi : i < t.f) :
    t.stopWeight i = t.survival i * (1 - t.continuation i) := ite_eq_left hi

theorem stopWeight_sum : ∑ i : t.StopIndex, t.stopWeight i.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range,sum_range_succ,stopWeight,ite_eq_right (lt_irrefl _)]
  refine Eq.trans ?_ (t.stop.total t.size.base t.f)
  congr 1
  exact sum_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)

def firstExit : PMF t.StopIndex := PMF.ofFintype
  (fun i => ENNReal.ofReal (t.stopWeight i.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (t.stopWeight_pos i.val).le),
      t.stopWeight_sum,ENNReal.ofReal_one])

theorem firstExit_point (i : t.StopIndex) : t.firstExit.toMeasure.real {i} = t.stopWeight i.val := by
  rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    firstExit,PMF.ofFintype_apply,ENNReal.toReal_ofReal (t.stopWeight_pos _).le]

theorem firstExit_average (F : ℕ → ℝ) :
    (∫ i, F i.val ∂t.firstExit.toMeasure) =
      (∑ i ∈ range t.f, t.stopWeight i * F i) + t.survival t.f * F t.f := by
  rw [integral_fintype .of_finite]
  simp only [t.firstExit_point,smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => t.stopWeight i * F i),sum_range_succ]
  rw [show t.stopWeight t.f = t.survival t.f from ite_eq_right (lt_irrefl _)]

theorem firstExit_tail (hi : i ≤ t.f) :
    t.firstExit.toMeasure.real {j | i ≤ j.val} = t.survival i := by
  induction i with
  | zero =>
    rw [show {j : t.StopIndex | 0 ≤ j.val} = Set.univ by ext; simp,
      probReal_univ]
    exact (t.stop.survive_zero N).symm
  | succ i ih =>
    let j : t.StopIndex := ⟨i,by omega⟩
    have h₁ : {k : t.StopIndex | i ≤ k.val} = {j} ∪ {k | i+1 ≤ k.val} := by
      ext k
      simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_singleton_iff,Fin.ext_iff,j]
      omega
    have h₂ : Disjoint ({j} : Set t.StopIndex) {k | i+1 ≤ k.val} := by
      rw [Set.disjoint_singleton_left]
      simp [j]
    have h := ih (by omega)
    rw [h₁,measureReal_union' (μ := t.firstExit.toMeasure) h₂ (measurableSet_singleton _),t.firstExit_point] at h
    change t.stopWeight i + _ = t.survival i at h
    rw [t.stopWeight_eq hi] at h
    rw [t.survival_next]
    linarith only [h]

end

section

variable {β : ℝ} {T : ℕ}

open Finset MeasureTheory Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {i : ℕ}

abbrev Stops (U : Finset Site) := ↥(t.B U) → t.StopIndex

def exits (U : Finset Site) : Measure (t.Stops U) :=
  Measure.pi fun _ => t.firstExit.toMeasure

instance exits_probability (U : Finset Site) : IsProbabilityMeasure (t.exits U) := by
  unfold exits
  infer_instance

def alive (i : ℕ) (z : t.Stops U) := univ.filter fun b => i ≤ (z b).val

theorem mem_alive (b : ↥(t.B U)) (z : t.Stops U) :
    b ∈ t.alive i z ↔ i ≤ (z b).val := by simp [alive]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Scale

section

variable {β : ℝ} {T : ℕ}

open NonGaussian Threshold Qualification

variable {ν : State} {α C N : ℝ} {r R : ℕ}

theorem density_pos (hν : Row β ν) (α : ℝ) (hr : 1 ≤ r) (hR : 1 ≤ R) :
    0 < whitePrice ν α R r :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hR) (Nat.cast_pos.mpr hr)) _)
    (precision_pos hν α hr hR)) (hν.boxSum_pos _)

namespace Growth
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth

variable (a : Growth β ν α C T)
include a

theorem magnetic_upper (hr : 1 ≤ r) (hR : r ≤ R) (hT : R ≤ T) :
    Threshold.axial ν r / Threshold.axial ν R ≤ C^2 * ((R:ℝ)/r)^(3/2-2*α) := by
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have ht := div_pos hy hx
  have he := a.gain r R hr hR hT
  rw [relative_ratio,← mul_div_assoc,le_div_iff₀
    (div_pos (Row.axial_pos a.free _) (Row.axial_pos a.free _))] at he
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht α)
  refine he.trans ((mul_le_mul_of_nonneg_left (a.harmonic r R hr hR hT)
    a.constant_pos.le).trans_eq ?_)
  rw [mul_left_comm _ (C^2),← Real.rpow_add ht,show α+(3/2-2*α) = 3/2-α by ring]
  ring

theorem volume_ratio (hr : 1 ≤ r) (he : (R:ℝ)/r = N) (hn : 1 < N) (hT : R ≤ T) (x y : ℝ) :
    ((r:ℝ)*N^x)^3 * Threshold.axial ν (Scale.radius r N y) ≤ C * boxSum ν R *
      N^(3*x - 3 + (Q ν r N 1 - Q ν r N y)) := by
  have ht := zero_lt_one.trans hn
  have ha := Row.axial_pos a.free R
  have hl : Scale.radius r N 1 = R := by rw [← he,radius_one hr]
  have hq : N^(3*x - 3) = (N^x)^3 / N^3 := by
    rw [Real.rpow_sub ht,Real.rpow_ofNat,← Real.rpow_mul_natCast ht.le]
    push_cast
    rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (a.volume (outer_pos hr he hn.le) hT).1 (Real.rpow_nonneg ht.le _))
  rw [Real.rpow_add ht,hq,Q_power a.free hn,hl,outer_eq hr he]
  exact le_of_eq (by field_simp)

theorem density_bound (hr : 1 ≤ r) (he : (R:ℝ)/r = N) (hn : 1 < N) (hT : R ≤ T) (x y : ℝ) :
    whitePrice ν α R r * (((r:ℝ)*N^x)^3 * Threshold.axial ν (Scale.radius r N y)) ≤
      C * N^(d α (D ν r N) - 3 + 2*epsilon α + 3*x - Q ν r N y) := by
  have ht := zero_lt_one.trans hn
  have hx := Row.boxSum_pos a.free R
  have hq := precision_eq a.free α hr (he.symm ▸ hn : 1 < (R:ℝ)/r)
  rw [he] at hq
  rw [whitePrice,he,hq]
  refine (mul_le_mul_of_nonneg_left (a.volume_ratio hr he hn hT x y)
    (by positivity : 0 ≤ N^(epsilon α) * N^(Scale.m α (Q ν r N) (D ν r N)) / boxSum ν R)).trans_eq ?_
  rw [← Real.rpow_add ht,div_mul_eq_mul_div,div_eq_iff hx.ne']
  rw [mul_left_comm,← Real.rpow_add ht]
  unfold Scale.m
  ring_nf

end Growth

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
end
