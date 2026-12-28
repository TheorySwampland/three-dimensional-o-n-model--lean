module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary

/-! The exact full-space two-point pairing for arbitrary magnetic
labels. The occurrence number is immaterial to the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (twoPoint_nonneg state_of_free)
open Trial.Magnetic (Tag)
open Thermal.Dose (pair)

def B (ν : Scale.State) (j k : Tag) : ℝ :=
  |j.2.2| / j.2.1.card * (|k.2.2| / k.2.1.card) *
    (∑ x ∈ j.2.1, ∑ y ∈ k.2.1, pair ν x y)

def tag (X : ℝ) (i : ℕ) (d : White.Tag) : Tag :=
  (i,{d.1},Real.sqrt (d.2 / X))

theorem symm (ν : Scale.State) (j k : Tag) : B ν j k = B ν k j := by
  have hp (x y : Site) : pair ν x y = pair ν y x := by
    unfold pair
    exact MeasureTheory.integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)
  rw [B,B,mul_comm (|j.2.2| / _),sum_comm]
  exact congrArg (_ * ·) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hp _ _)

variable {ν : Scale.State}

theorem pair_eq (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    pair ν x y = twoPoint ν (y-x) :=
  integral_spin_inner_eq (state_of_free hν).stationary x y

theorem nonneg (hν : IsFreeBoundaryState betaChi ν) (j k : Tag) : 0 ≤ B ν j k := by
  unfold B
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    (twoPoint_nonneg hν _).trans_eq (pair_eq hν _ _).symm)

theorem singleton (ν : Scale.State) (j : Tag) (X : ℝ) (i : ℕ) (d : White.Tag) :
    B ν j (tag X i d) =
      |j.2.2| / j.2.1.card * Real.sqrt (d.2 / X) * ∑ x ∈ j.2.1, pair ν x d.1 := by
  simp [B,tag,abs_of_nonneg (Real.sqrt_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
end
