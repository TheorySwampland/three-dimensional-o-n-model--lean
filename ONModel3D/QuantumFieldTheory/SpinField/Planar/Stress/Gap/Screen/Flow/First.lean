module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Band

/-!
# The first moment of the wall prediction of a bounded array
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


theorem push_tower (hX : IsBoundedObservable X) (hx : x ∈ box s)
    (hs : r + s ≤ R) (hr : 0 < r) :
    wall R (push x (wall r X)) = wall R (push x X) := by
  have he : push x (wall r X) = gibbsAverage (move x (box (r-1))) (push x X) :=
    gibbsAverage_shift hX.1 _ _
  rw [he]; unfold wall
  refine gibbsAverage_tower ?_ (hX.translate _)
  intro y hy
  have hu : y - x ∈ box (r-1) := (mem_move x _).mp (by simpa using hy)
  exact Cut.box_subset (by omega : (r-1)+s ≤ R-1) (by simpa using add_mem hu hx)

theorem push_prediction (h : Costs n C A) (hr : n ≤ r)
    (hx : x ∈ box r) (hX : Posterior.Local r X) :
    prediction (push x X) (3*r) ≤ C * prediction X r := by
  have hr₀ : 0 < r := by have := h.lower; omega
  have hx' : x ∈ box (3*r) := Cut.box_subset (by omega) hx
  have Y : IsBoundedObservable (push x (wall r X)) := (hX.wall hr₀).bounded.translate x
  have V : IsBoundedObservable (push x X) := hX.bounded.translate x
  have he : prediction (push x X) (3*r) = prediction (push x (wall r X)) (3*r) := by
    rw [prediction_wall V.1, prediction_wall Y.1]
    exact congrArg (fun Z : Observable => ∫ σ, |Z σ| ∂(freeCube (3*r)).toMeasure)
      (push_tower hX.bounded hx (by omega : r+r ≤ 3*r) hr₀).symm
  rw [he, prediction_wall hX.bounded.1]
  exact (prediction_le_integral (by omega : 0 < 3*r) Y.1 (Y.integrable _)).trans
    (h.one hr (by omega) hx' (hX.wall hr₀))

theorem prediction_sum {ι : Type} {T : Finset ι} {F : ι → Observable}
    (h : ∀ i ∈ T, IsBoundedObservable (F i)) (r : ℕ) :
    prediction (∑ i ∈ T, F i) r ≤ ∑ i ∈ T, prediction (F i) r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using (prediction_smul 0 (atom 0) r).le
  | @insert i T hi ih =>
    have hh : ∀ j ∈ T, IsBoundedObservable (F j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (prediction_add_le (h i (Finset.mem_insert_self _ _))
      (Odd.bounded_sum hh) r).trans (add_le_add le_rfl (ih hh))

theorem card_le (hr : 0 < r) : ((box r).card:ℝ) ≤ 27 * (r:ℝ)^3 := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact (pow_le_pow_left₀ (by positivity) (by linarith : 2 * (r:ℝ) + 1 ≤ 3 * r) 3).trans_eq
    (by ring)

theorem card_ge (r : ℕ) : (r:ℝ)^3 ≤ ((box r).card:ℝ) := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r]) _

theorem first (h : Costs n C A) (hp : Predictions r B) (hb : 0 < B) (hr : n ≤ r)
    (i : Fin 3) (ha : ∀ x, |a x| ≤ 1) :
    prediction (array r i a) (3*r) ≤ (27*C*B)*r := by
  have hr' : 0 < r := by have := h.lower; omega
  have hpos : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'
  have hc := h.pos
  refine (prediction_sum (F := fun x => a x • push x (atom i))
    (fun x _ => ((atom_local i).bounded.translate x).smul _) _).trans ?_
  calc
    _ ≤ ∑ _ ∈ box r, C * (B / (r:ℝ)^2) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [prediction_smul]
      refine (mul_le_of_le_one_left (prediction_nonneg _ _) (ha x)).trans ?_
      refine (push_prediction h hr hx ((atom_local i).mono hr')).trans
        (mul_le_mul_of_nonneg_left ?_ hc.le)
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hp r le_rfl i
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (card_le hr') (by positivity :
        0 ≤ C * (B/(r:ℝ)^2))).trans_eq (by field_simp)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
