module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Window

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Sharpen the box estimate on two concentrated magnetic tests. Only
one of them pays a singular integral, even if all the other tests overlap. -/

open Metric Finset
open Fixed.Construction.ContactGrid.TwoPointRow (ball_cost)

variable {n : ℕ} {i j : Fin n} {L : Fin n → Set (Point 2)} {Δ d : ℝ}

def slot (L : Fin n → Set (Point 2)) (i j : Fin n) (x : Point 2) (d : ℝ)
    (k : Fin n) : Set (Point 2) :=
  if k = i ∨ k = j then closedBall x (4*d) else L k

def box (L : Fin n → Set (Point 2)) (i j : Fin n) (x : Point 2) (d : ℝ) :
    Set (Config 2 n) := Set.univ.pi (slot L i j x d)

theorem slot_finite (hL : ∀ k, volume (L k) ≠ ⊤) (i j : Fin n)
    (x : Point 2) (d : ℝ) (k : Fin n) : volume (slot L i j x d k) ≠ ⊤ := by
  unfold slot
  split
  · exact (isCompact_closedBall _ _).measure_lt_top.ne
  exact hL _

theorem box_measurable (hL : ∀ k, MeasurableSet (L k)) (i j : Fin n)
    (x : Point 2) (d : ℝ) : MeasurableSet (box L i j x d) := by
  refine MeasurableSet.univ_pi fun k => ?_
  unfold slot
  split
  · exact measurableSet_closedBall
  exact hL k

def scale (j : Fin n) (d : ℝ) (k : Fin n) : ℝ := if k = j then 4*d else 1

private theorem scale_pos (j : Fin n) (hd : 0 < d) (k : Fin n) : 0 < scale j d k := by
  unfold scale
  split <;> positivity

def slotBound (Δ : ℝ) (L : Fin n → Set (Point 2)) (i j k : Fin n) : ℝ :=
  if k = i then (4:ℝ)^3 * volume.real (closedBall (0 : Point 2) 1)
  else if k = j then
    ((n:ℝ)+2) * rowCost Δ 1 (closedBall (0 : Point 2) 1) * (4:ℝ)^(3-2*Δ)
  else ((n:ℝ)+2) * rowCost Δ 1 (L k)

private theorem slot_bound (hΔ : 0 < Δ) (hd : 0 < d) (hd' : 4*d ≤ 1)
    (hij : i ≠ j) (x : Point 2) (k : Fin n) :
    expense Δ i (scale j d) (slot L i j x d) k ≤
      slotBound Δ L i j k * (if k = i then d^3 else 1) * (if k = j then d^(3-2*Δ) else 1) := by
  by_cases hki : k = i
  · subst k
    have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    simp only [expense, slot, slotBound, hij, true_or, ite_true, ite_false, mul_one]
    rw [Measure.addHaar_real_closedBall' volume x (by positivity), hdim]
    exact le_of_eq (by ring)
  by_cases hkj : k = j
  · subst k
    have he := ball_cost (p := 2*Δ) (by positivity) (by positivity) hd' x
    rw [mul_div_cancel_left₀ Δ (by norm_num : (2:ℝ) ≠ 0)] at he

    simp only [expense, slot, scale, slotBound, hki, or_true, ite_true, ite_false, mul_one]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+2)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hd.le]
    ring
  simp [expense, slotBound, slot, scale, hki, hkj]

theorem magnetic_box (hΔ : 0 < Δ) (hu : Δ < 3/2)
    (hL : ∀ k, volume (L k) ≠ ⊤) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → 4*d ≤ 1 → ∀ x : Point 2,
      ∀ e : Equiv.Perm (Fin n), Last e i →
        IntegrableOn (magneticWeight Δ e) (box L i j x d) ∧
        (∫ y in box L i j x d, magneticWeight Δ e y) ≤ C * d^(6-2*Δ) := by
  let C := ∏ k, slotBound Δ L i j k
  refine ⟨max 1 C, one_pos.trans_le (le_max_left _ _), fun d hd hd' x e he => ?_⟩
  have hU := slot_finite hL i j x d
  have hp := scale_pos j hd
  refine ⟨(magneticWeight_box hΔ hu hU hp e).1,
    (expense_product hΔ hu hU hp he).trans ?_⟩
  refine (prod_le_prod₀ (fun k _ => expense_nonneg hΔ hu hU hp k)
    (fun k _ => slot_bound hΔ hd hd' hij x k)).trans ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

  rw [mul_assoc, ← Real.rpow_natCast d 3, ← Real.rpow_add hd,
    show ((3:ℕ):ℝ) + (3-2*Δ) = 6-2*Δ by push_cast; ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd.le _)

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
