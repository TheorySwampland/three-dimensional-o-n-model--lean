module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Probe

/-! The main mask marks one slot. The coefficient of the reference
pair has two extra cutoffs, in the smoothing scale and the relative
separation. Their absolute values are bounded by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Selection.Observation.Estimate renaming weight → testWeight
open Ward.Blur (triple)
open Tail (truncate pairWeight)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) {n : ℕ} (a : Spacing)
    (D : Finset Site) (r : ℕ)

theorem packet_mask (l : Fin n → Fin 2) (f : Fin n → RealTest) (k : Fin n)
    (A : Site → Site → ℝ) (y : Site) :
    packet D (mask (samples ν a f) k (fun z => triple r (A z) y)) l =
      piece D l (coefficient r (testWeight ν a f) (fun x => A (x k))) y := by
  funext σ
  simp only [packet_expand, mass_mask]
  rfl

variable (s : Spacing) (p : RealTest) (q : ℕ)

theorem packet_pinned (l : Fin 2 → Fin 2) (A : (Fin 2 → Site) → Site → ℝ) (y : Site) :
    (fun σ => ∑ z ∈ D, packet D
      (pinned (samples ν a (fun _ => truncate s p))
        (fun x => Contact.retained q x * triple r (A x) y) z) l σ) =
      piece D l (coefficient r (pairWeight ν a s p q) A) y := by
  funext σ
  let W := samples ν a (fun _ : Fin 2 => truncate s p)
  let g (x : Fin 2 → Site) := Contact.retained q x * triple r (A x) y
  let F (x : Fin 2 → Site) := ∏ i, (σ (x i)).val (l i)
  simp_rw [packet_expand]
  change (∑ z ∈ D, smear D (pinned W g z) F) = _
  rw [← smear_pinned]
  refine Finset.sum_congr rfl fun z _ => ?_
  let x := tupleEmbedding 2 D z
  change mass W x * (g x * F x) =
    (Contact.retained q x * mass W x * triple r (A x) y) * F x
  dsimp only [g]
  ring

theorem pairWeight_bound (x : Fin 2 → Site) :
    |pairWeight ν a s p q x| ≤ |testWeight ν a (fun _ => p) x| := by
  rw [pairWeight, abs_mul, abs_of_nonneg (Contact.retained_nonneg q x)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Contact.retained_le q x)).trans ?_
  unfold testWeight
  have he (i : Fin 2) : |sampleCoeff ν a (truncate s p) (x i)| ≤ |sampleCoeff ν a p (x i)| := by
    rw [sampleCoeff, sampleCoeff, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [Real.norm_eq_abs] using
      Tail.dominated s p (ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint a.val (x i))
  rw [Fin.prod_univ_two, Fin.prod_univ_two, abs_mul, abs_mul]
  exact mul_le_mul (he 0) (he 1) (abs_nonneg _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
