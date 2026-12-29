module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Keep
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith

/-! The preassigned first failure of a thermal window has the exact continuation ratio at each active stage. The last index is reserved for a surviving candidate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory
open scoped ENNReal

open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i : ℕ}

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

theorem firstExit_conditional (hi : i < t.f) :
    t.firstExit.toMeasure.real {j | i+1 ≤ j.val} / t.firstExit.toMeasure.real {j | i ≤ j.val} =
      t.continuation i := by
  rw [t.firstExit_tail hi,t.firstExit_tail hi.le,t.survival_next,
    mul_div_cancel_left₀ _ (t.survival_pos _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
