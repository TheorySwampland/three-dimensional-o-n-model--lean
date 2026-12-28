module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.PoleLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Transfer

/-! The leading stress–magnetization product at any one marked point.
Only the pure three-spin fusion is used for its magnetic multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian Insertion.Wick Stress.Geometry
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {u : Point 2}
  {y : Config 2 n} {A : Tensor}

/-- Leading coefficient in every separated magnetic background. -/
def Leading (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∀ (i : Fin n) (u : Point 2), u ≠ 0 → ∀ A : Tensor, A.IsSymm →
    Tendsto (fun s : ℝ => s^3 * singleStress G A l y (y i + s • u)) (𝓝[>] 0)
      (𝓝 (K n l y * leading Δ A u))

theorem leading_of_fusion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) (hf : Fusion.Magnetic K Δ) :
    Leading G K Δ := by
  intro m l z hz i v hv D hD
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have he := head_transfer hν hS h hG hg hp hf hD hv (l i) (remove i l)
      (recenter_distinct hz i)
    erw [recenter_magnetic hg hG hz l i] at he
    have hlim := he.add ((reference_limit ht D (l i) hv).const_mul (K (m+1) l z))
    simp only [sub_add_cancel, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [stress_eventually hz i hv] with s hs
    exact congrArg (s^3 * ·) (recenter_stress hg l i hs D).symm

def leadingEntry (Δ : ℝ) (a b : Fin 3) (u : Point 2) : ℝ :=
  -(3 * Δ) / (8 * Real.pi) * (1 / radius u ^ 3) * angular u a b

theorem leading_unit (Δ : ℝ) (a b : Fin 3) (u : Point 2) :
    leading Δ (Splitting.symmetricPart (Matrix.single a b 1)) u = leadingEntry Δ a b u := by
  have hsym : angular u b a = angular u a b := by
    simp only [angular, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, mul_comm (u b), eq_comm (a := b) (b := a)]
  have hand (p q : Prop) [Decidable p] [Decidable q] (r : ℝ) :
      (if p ∧ q then r else 0) = if p then (if q then r else 0) else 0 := by
    split_ifs <;> grind
  unfold leading leadingEntry
  congr 1
  simp [Fixed.contraction, Splitting.symmetricPart, Matrix.single_apply,
    add_mul, mul_add, mul_ite, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel, hand, hsym]
  ring

theorem Leading.entry_limit (hl : Leading G K Δ) (hg : G.IsConservedTraceless)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (i : Fin n) (hu : u ≠ 0)
    (a b : Fin 3) :
    Tendsto (fun s : ℝ => s^3 * entry G l y a b (y i + s • u)) (𝓝[>] 0)
      (𝓝 (K n l y * leadingEntry Δ a b u)) := by
  let A : Tensor := Matrix.single a b 1
  have ht := hl n l y hy i u hu _ (Splitting.symmetricPart_symm A)
  rw [show leading Δ (Splitting.symmetricPart A) u = _ from leading_unit Δ a b u] at ht
  refine ht.congr' ?_
  filter_upwards [stress_eventually hy i hu] with s hs
  exact congrArg (s^3 * ·) (Splitting.head_symmetric hg hs (.inl ∘ l) A)

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
