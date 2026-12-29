module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Total

/-! The part of the quadratic coefficient with the source
on the marked end is bounded in lattice second moment. The reported
table itself is unrestricted in size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

variable {I J E F : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype F]

open MeasureTheory

def positive (ν : Collision.State) (B A : Table) : Observable :=
  ∑ k, ∑ i, ∑ j, (B.weight k * A.weight i * A.weight j) •
    ((1/2:ℝ) • (corr ν (A.word i / A.word j) •
      (cosine (B.word k) * cosine (A.word i * A.word j)) +
      corr ν (A.word i * A.word j) •
      (cosine (B.word k) * cosine (A.word i / A.word j))))

private theorem labels (X : Layout I E) (Y : Layout J F) :
    positive ν X.table Y.table =
      (1/2:ℝ) • (Layout.total ν X Y false + Layout.total ν X Y true) := by
  let L (i : E) (a b : F) :=
    (1/2:ℝ) • (Layout.term ν X Y false i a b + Layout.term ν X Y true i a b)
  have he : (1/2:ℝ) • (Layout.total ν X Y false + Layout.total ν X Y true) =
      ∑ i, ∑ a, ∑ b, L i a b := by
    simp only [Layout.total,Layout.piece,L,← Finset.sum_add_distrib,Finset.smul_sum]
  rw [he,← (Fintype.equivFin E).symm.sum_comp (fun i => ∑ a, ∑ b, L i a b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let j := (Fintype.equivFin E).symm i
  rw [← (Fintype.equivFin F).symm.sum_comp (fun a => ∑ b, L j a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  let c := (Fintype.equivFin F).symm a
  rw [← (Fintype.equivFin F).symm.sum_comp (fun b => L j c b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  let d := (Fintype.equivFin F).symm b
  change (X.weight j * Y.weight c * Y.weight d) •
    ((1/2:ℝ) • (corr ν (Y.word c / Y.word d) •
      (cosine (X.word j) * cosine (Y.word c * Y.word d)) +
      corr ν (Y.word c * Y.word d) •
      (cosine (X.word j) * cosine (Y.word c / Y.word d)))) = L j c d
  simp only [L,Layout.term,Layout.scalar,Layout.mark,Layout.sample,
    Bool.not_false,Bool.not_true,double_true,double_false,smul_add,smul_smul]
  congr 2 <;> ring

private theorem half (ν : Collision.State) (X Y : Observable) :
    expectation ν (((1/2:ℝ) • (X+Y))^2) ≤ expectation ν (X^2) + expectation ν (Y^2) := by
  rw [← map_add]
  let F := ((1/2:ℝ) • (X+Y))^2
  let H := X^2+Y^2
  have hi (f : Observable) : Integrable f (ν.toMeasure) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine integral_mono (hi F) (hi H) fun σ => ?_
  simp only [ContinuousMap.pow_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
  nlinarith only [sq_nonneg (X σ-Y σ),sq_nonneg (X σ+Y σ)]

theorem positive_bound (hν : Active ν) (hz : 0 ≤ z)
    {X : Layout I E} {Y : Layout J F}
    (hX : X.Ready ν z D 1) (hY : Y.Ready ν z D 2)
    (hf : Apart ν z D X.domain Y.domain) :
    (∫ σ, (positive ν X.table Y.table σ)^2 ∂ν.toMeasure) ≤
      Layout.index I J D * X.pairCost * (Y.squareCost false + Y.squareCost true) := by
  change expectation ν ((positive ν X.table Y.table)^2) ≤ _
  rw [labels,mul_add]
  exact (half ν _ _).trans
    (add_le_add (Layout.total_bound hν hz hX hY hf false)
      (Layout.total_bound hν hz hX hY hf true))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
