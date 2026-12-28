module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Row

/-!
# Bounding an arbitrary finite sum of spectator measurements
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Stress.Geometry Insertion Insertion.Radial

open Fixed.Shell.Visitor (labels)
open Difference (MagneticSpace)

variable {B δ t : ℝ} {k m n : ℕ} {o : Point 2} {x : Config 2 k}
    {y : Config 2 m} {D : Tensor} {w : Fin k → ℝ} {f : ℝ → ℝ}

def Represented (K : Kernel 2) (Δ B : ℝ) (D : Tensor) (a δ C : ℝ) (d : ℕ)
    (f : ℝ → ℝ) : Prop :=
  ∃ T : MagneticSpace K Δ →L[ℝ] ℝ, ‖T‖ ≤ C * (δ⁻¹)^d ∧ ∀ t : ℝ, 0 < t → t ≤ 2*a →
    f t = T (Expansion.probe (magneticExtension K) Δ B D [] (4*a)⁻¹ t)

theorem Represented.congr {g : ℝ → ℝ} (h : Represented K Δ B D a δ C d f)
    (he : ∀ t : ℝ, 0 < t → t ≤ 2*a → g t = f t) : Represented K Δ B D a δ C d g := by
  obtain ⟨T,hT,hf⟩ := h
  exact ⟨T,hT,fun t ht ht' => (he t ht ht').trans (hf t ht ht')⟩

theorem Represented.combine (hΔ : 0 ≤ Δ) (hu : Δ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (ht : δ ≤ t)
    (A : Tensor) {f : Index → ℝ → ℝ} (hf : ∀ i, Represented K Δ B D a δ C d (f i)) :
    Represented K Δ B D a δ ((∑ i, amount Δ B A i) * C) (3+d)
      (fun s => ∑ i, coefficient Δ B t A i * f i s) := by
  unfold Represented at hf
  choose T hT he using hf
  refine ⟨∑ i, coefficient Δ B t A i • T i, ?_, ?_⟩
  · refine (norm_sum_le Finset.univ (fun i => coefficient Δ B t A i • T i)).trans ?_
    rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (ContinuousLinearMap.opNorm_smul_le (coefficient Δ B t A i) (T i)).trans ?_
    rw [Real.norm_eq_abs]
    refine (mul_le_mul (coefficient_bound hΔ hu hδ h₁ ht B A i)
      (hT i) (T i).opNorm_nonneg (mul_nonneg (amount_nonneg ..) (by positivity))).trans_eq ?_
    rw [pow_add]
    ring
  · intro s hs hs'
    simp only [sum_apply,smul_apply,smul_eq_mul,he _ s hs hs']

def total (q Δ B : ℝ) : ∀ k : ℕ, (Fin k → Tensor) → ℕ → ℝ
  | 0, _, m => rate q m
  | k+1, A, m => (∑ i, amount Δ B (A 0) i) * total q Δ B k (Fin.tail A) (m+2)

theorem total_nonneg {q : ℝ} (hq : 0 < q) (Δ B : ℝ) (A : Fin k → Tensor) (m : ℕ) :
    0 ≤ total q Δ B k A m := by
  induction k generalizing m with
  | zero => exact rate_nonneg hq _
  | succ k ih =>
    rw [total]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => amount_nonneg ..) (ih _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior
end
