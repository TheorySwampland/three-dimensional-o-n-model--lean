module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Polar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Color

/-! Pass between a fixed finite sequence of color labels and the
one-tensor specialization of the ordered real kernel. The only
reindexing changes the parenthesization of finite cardinalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter Matrix Stress.Geometry Stress.Inversion ScalarStressKernel
open Splitting (symmetricPart symmetricPart_symm)

namespace Shear.Single

variable {K : Kernel 2} {Δ B : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

open Stress.Geometry.Color (labels kernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsSeparated)

variable {G : ScalarStressKernel 2 (Fin 2)}

theorem invert_cast {m : ℕ} (hm : m = n) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n)
    (h : G m (reflected (l ∘ Fin.cast hm) (y ∘ Fin.cast hm)) (inversion ∘ (y ∘ Fin.cast hm)) =
      Inversion.factor Δ (l ∘ Fin.cast hm) (y ∘ Fin.cast hm) * G m (l ∘ Fin.cast hm) (y ∘ Fin.cast hm)) :
    G n (reflected l y) (inversion ∘ y) = Inversion.factor Δ l y * G n l y := by
  subst m
  exact h

theorem invert_first (hg : IsPolarized G)
    (hi : ∀ c : ℕ → Fin 2, StressTensor.Primary.Inverts Δ (kernel hg c) 1)
    (A : Tensor) (l : Fin n → Fin 2) : Inverts G Δ (Fin.cons (.inr A) (.inl ∘ l)) := by
  let c : ℕ → Fin 2 := fun i => if hi : i < n then l ⟨i,hi⟩ else 0
  have he : (fun i : Fin n => Sum.inl (β := Tensor) (c i.val)) = .inl ∘ l := by
    funext i
    simp [c]
  intro y hy hn
  have hp : Fin.append (![y 0]) (Fin.tail y) = y ∘ Fin.cast (Nat.add_comm 1 n) := by
    rw [Fin.append_left_eq_cons, Matrix.cons_val_zero, Fin.cons_self_tail]
  have hl : labels c n (![A]) = Fin.cons (.inr A) (.inl ∘ l) ∘ Fin.cast (Nat.add_comm 1 n) := by
    rw [labels, he, Fin.append_left_eq_cons]
    rfl
  have hs : IsSeparated (![y 0]) (Fin.tail y) := by
    change Function.Injective (Fin.append _ _)
    rw [hp]
    exact hy.comp (finCongr (Nat.add_comm 1 n)).injective
  have h0 : ∀ i, Fin.append (![y 0]) (Fin.tail y) i ≠ 0 := by
    rw [hp]
    exact fun i => hn _
  refine invert_cast (Nat.add_comm 1 n) _ _ ?_
  rw [← hp, ← hl]
  exact inverts_ordered hg c (hi c) _ _ _ hs h0

theorem spin_inverts (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (B : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2 ⊕ Tensor) :
    Inverts (ordered K Δ B) Δ (Fin.cons (.inl i) l) := by
  intro y hy hn
  exact (hc.primary _ (Fin.cons (.inl i) l) y hy).2 hn

theorem other_inverts (K : Kernel 2) (Δ B : ℝ) {l : Fin (n+1) → Fin 2 ⊕ Tensor}
    {i : Fin n} {D : Tensor} (hi : l i.succ = .inr D) : Inverts (ordered K Δ B) Δ l := by
  intro y _ _
  let Q := QFTInfra.CFT.reflection (y i.succ)
  have hh : reflected l y i.succ = .inr (Q * D * Q.transpose) := by
    rw [reflected, hi]
    rfl
  rw [ordered_tail K Δ B _ hh, ordered_tail K Δ B _ hi, mul_zero]

end Shear.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
