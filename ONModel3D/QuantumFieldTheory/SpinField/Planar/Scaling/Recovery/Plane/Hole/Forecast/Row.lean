module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance.Limit

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast

open MeasureTheory Finset UniqueCFT.Entropy Assembly Variance
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Prior.Square (shannon)

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] {D A : Finset α}
    (μ : ProbabilityMeasure (α → Bool)) (ha : A ⊆ D)

def table (ha : A ⊆ D) (f : Pattern D → ℝ)
    (x : Pattern (D \ A)) (y : Pattern A) : ℝ :=
  f ((divide ha).symm (x,y))

theorem sum_table (f : Pattern D → ℝ) :
    (∑ x, ∑ y, table ha f x y) = ∑ p, f p := by
  rw [← (divide ha).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

def joint (μ : ProbabilityMeasure (α → Bool)) (ha : A ⊆ D) :=
  table ha (fun p => weight μ p)

theorem joint_mass (x : Pattern (D \ A)) : mass (joint μ ha) x = weight μ x := by
  unfold mass joint table divide
  simp_rw [weight_split μ disjoint_sdiff_self_left (sdiff_union_of_subset ha) x]
  rw [← mul_sum, sum_weight, mul_one]

theorem total_mass : (∑ x, mass (joint μ ha) x) = 1 := by
  simp_rw [joint_mass]
  exact sum_weight μ _

def forecast (μ : ProbabilityMeasure (α → Bool)) (ha : A ⊆ D) (f : Pattern D → ℝ) :=
  mean (joint μ ha) (table ha f)

theorem forecast_le {f : Pattern D → ℝ} (hf : ∀ p, |f p| ≤ 1) (x : Pattern (D \ A)) :
    |forecast μ ha f x| ≤ 1 :=
  mean_bound (p := joint μ ha) (h := table ha f)
    (fun _ _ => weight_nonneg μ _) (fun _ _ => hf _) x

theorem forecast_eq (f : Pattern D → ℝ) :
    (∑ p : Pattern D, weight μ p * (f p - forecast μ ha f (rest A p))^2) =
      error (joint μ ha) (table ha f) := by
  rw [← sum_table ha]
  simp only [table,divide_rest,error,joint,forecast]

variable {Y Z : ι → Finset α} (hy : ∀ i, Y i ⊆ D) (hz : ∀ i, Z i ⊆ D)
    (hd : ∀ i, Disjoint (Y i) (Z i))
    (hp : ∀ i j, i ≠ j → Disjoint (Y i ∪ Z i) (Y j ∪ Z j))

def proposal (μ : ProbabilityMeasure (α → Bool))
    (hy : ∀ i, Y i ⊆ D) (hz : ∀ i, Z i ⊆ D) (S : Finset ι) :=
  table (fit S hy) (fun p => amplitude μ hy hz S p ^ 2)

include hd hp

theorem proposal_sum (S : Finset ι) (x : Pattern (D \ S.biUnion Y)) :
    (∑ y, proposal μ hy hz S x y) = 1 := by
  rw [proposal]
  exact (row_eq (fit S hy) (amplitude μ hy hz S) x).symm.trans (normalized μ hy hz hd hp S x)

theorem entropy_bound (S : Finset ι) :
    entropy (joint μ (fit S hy)) (proposal μ hy hz S) ≤
      ∑ i ∈ S, cmi (shannon μ) (Y i) (Z i) (D \ (Y i ∪ Z i)) := by
  refine le_trans ?_ (Entropy.chain μ D S Y Z hy hz (fun i _ => hd i) (fun i _ j _ => hp i j))
  rw [← sum_table (fit S hy)]
  simp only [Variance.entropy,likelihood,joint_mass]
  exact le_of_eq (by simp only [proposal,table,divide_rest,amplitude_sq,joint])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast
end
