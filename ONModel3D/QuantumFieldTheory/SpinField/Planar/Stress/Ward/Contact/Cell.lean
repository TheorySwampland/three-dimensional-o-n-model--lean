module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Active

/-! Two separated concentration scales. Integrate the marked slot last,
so its cost is the ordinary volume of its small ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Insertion.Small Wick Metric Finset
open Fixed.Construction.ContactGrid.TwoPointRow (ball_cost)

variable {n : ℕ} {i j : Fin n} {L : Fin n → Set (Point 2)} {u v : ℝ}

def region (L : Fin n → Set (Point 2)) (i j : Fin n) (x : Point 2) (u v : ℝ)
    (b : Fin n) : Set (Point 2) :=
  if b = i then closedBall x (2*u) else if b = j then closedBall x v else L b

def cell (L : Fin n → Set (Point 2)) (i j : Fin n) (x : Point 2) (u v : ℝ) :
    Set (Config 2 n) := Set.univ.pi (region L i j x u v)

theorem region_finite (hL : ∀ b, volume (L b) ≠ ⊤) (i j : Fin n)
    (x : Point 2) (u v : ℝ) (b : Fin n) : volume (region L i j x u v b) ≠ ⊤ := by
  unfold region
  split_ifs
  · exact (isCompact_closedBall _ _).measure_lt_top.ne
  · exact (isCompact_closedBall _ _).measure_lt_top.ne
  exact hL _

theorem cell_measurable (hL : ∀ b, MeasurableSet (L b)) (i j : Fin n)
    (x : Point 2) (u v : ℝ) : MeasurableSet (cell L i j x u v) := by
  refine MeasurableSet.univ_pi fun b => ?_
  unfold region
  split_ifs
  · exact measurableSet_closedBall
  · exact measurableSet_closedBall
  exact hL b

def sizeScale (j : Fin n) (v : ℝ) (b : Fin n) : ℝ := if b = j then v else 1

def regionCost (Δ : ℝ) (L : Fin n → Set (Point 2)) (i j b : Fin n) : ℝ :=
  if b = i then (2:ℝ)^3 * volume.real (closedBall (0 : Point 2) 1)
  else if b = j then ((n:ℝ)+2) * rowCost Δ 1 (closedBall (0 : Point 2) 1)
  else ((n:ℝ)+2) * rowCost Δ 1 (L b)

theorem region_bound (hΔ : 0 < Δ) (hu : 0 < u) (hv : 0 < v) (hv' : v ≤ 1)
    (hij : i = j → v = 1) (x : Point 2) (b : Fin n) :
    expense Δ i (sizeScale j v) (region L i j x u v) b ≤
      regionCost Δ L i j b * (if b = i then u^3 else 1) * (if b = j then v^(3-2*Δ) else 1) := by
  by_cases hbi : b = i
  · subst b
    have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    have he : (if i = j then v^(3-2*Δ) else 1) = 1 := by
      split
      · rw [hij ‹i = j›, Real.one_rpow]
      rfl
    simp only [expense, region, regionCost, he, ite_true, mul_one]
    rw [Measure.addHaar_real_closedBall' volume x (by positivity), hdim]
    exact le_of_eq (by ring)
  by_cases hbj : b = j
  · subst b
    have he := ball_cost (p := 2*Δ) (by positivity) hv hv' x
    rw [mul_div_cancel_left₀ Δ (by norm_num : (2:ℝ) ≠ 0)] at he
    simp only [expense, region, sizeScale, regionCost, hbi, ite_true, ite_false, mul_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  simp [expense, regionCost, region, sizeScale, hbi, hbj]

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
