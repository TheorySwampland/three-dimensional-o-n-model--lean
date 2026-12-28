module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Counter

/-! Estimates for the uncorrected moments at separated positions.
The same three one-bond readings serve all sites and all orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed (prediction gibbsAverage IsBoundedObservable)
open Stress.Fixed.Construction (prediction_wall)

variable {B K n s r k : ℕ} {X : Probe} {x : Fin k → LatticeBond} {T : ℕ → ℝ}
  {C M D η : ℝ} {p : Pair}

theorem one_local (s : ℕ) (hm : 1 ≤ M) : Local 1 s M := by
  refine ⟨IsBoundedObservable.of_continuous continuous_const, fun _ _ _ => rfl, ?_⟩
  rw [prediction_wall (X := 1) measurable_const]
  simpa [gibbsAverage] using hm

theorem raw_mixed (hn : Ring.Fits B K n) (hx : ∀ j, x j ∈ bonds B K n) (T : ℕ → ℝ)
    (X : Probe) (S : Finset (Fin k)) :
    raw T n x X S = mixed X (fun i : ↥S => (x i).1) (fun i => bond T n (x i).2) := by
  rw [raw, mixed]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← Finset.prod_coe_sort S]
  exact congrArg (X σ * ·) (Finset.prod_congr rfl fun i _ =>
    (bond_translate hn T (hx i) σ).symm)

def vacuumCost (k : ℕ) (C M : ℝ) :=
  ∑ S : Finset (Fin k), C * M * (C * M) ^ S.card

theorem vacuumCost_nonneg (k : ℕ) (hC : 0 < C) (hm : 1 ≤ M) : 0 ≤ vacuumCost k C M :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem vacuum_bound (hc : Pin C) (hC : 0 < C) (hm : 1 ≤ M)
    (hn : Ring.Fits B K n) (hx : ∀ j, x j ∈ bonds B K n)
    (ha : Cubes s (fun i => (x i).1) (fun _ => r))
    (hf : ∀ j, Local (bond T n j) r M) (S : Finset (Fin k)) :
    |raw T n x 1 S| ≤ vacuumCost k C M := by
  rw [raw_mixed hn hx]
  refine ((ha.subset S).product hC hc (one_local s hm)
    (fun i : ↥S => hf (x i).2)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  exact Finset.single_le_sum (f := fun U : Finset (Fin k) => C * M * (C * M) ^ U.card)
    (fun _ _ => by positivity) (Finset.mem_univ S)

theorem inserted_bound (hc : Pin C) (hC : 0 < C) (h : Geometry p B K n)
    (hx : ∀ j, x j ∈ bonds B K n)
    (ha : Cubes (front B K n) (fun i => (x i).1) (fun _ => r))
    (hp : prediction p.X (front B K n) ≤ M)
    (hf : ∀ j, ∃ G, Change (bond T n j) G r M η D) (S : Finset (Fin k)) :
    |raw T n x p.X S| ≤ (∫ σ, p.X σ ∂vacuum) * D ^ S.card +
      S.card * price C M S.card * η := by
  choose G hG using hf
  rw [raw_mixed h.fits hx]
  simpa only [Fintype.card_coe] using replace hc hC (ha.subset S) (front_local h hp)
    p.near_nonneg (fun i : ↥S => hG (x i).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
