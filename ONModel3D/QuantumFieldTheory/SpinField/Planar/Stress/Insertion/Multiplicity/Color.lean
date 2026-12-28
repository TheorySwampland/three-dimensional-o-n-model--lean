module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Angle

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The internal signs, magnetic permutations, and central inversion
act trivially on the radial reference tensor. -/

open NonGaussian Scaling Fixed
open WardFlux.Single
open Stress.Visible.Spin
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B p q δ : ℝ}
    {G F : ScalarStressKernel 2 (Fin 2)} {c : Part}
    {T W : Family (Primary G Δ 3)} {x : Space G Δ}

open Splitting

variable {n : ℕ} {y : Config 2 n}

theorem single_color (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (e : Equiv.Perm (Fin 2))
    (s : Fin 2 → Bool) (hy : Function.Injective (Gap.withCenter y)) :
    Shear.single K Δ B A l (0,y) =
      (∏ i, Color.coeff s (l i)) * Shear.single K Δ B A (e ∘ l) (0,y) := by
  have hm (m : ℕ) (u : Fin m → Fin 2) :
      Transports (magneticExtension K) (magneticExtension K) e (Color.coeff s) (.inl ∘ u) := by
    intro p hp
    change magneticExtension K m (.inl ∘ u) p =
      (∏ i, Color.coeff s (u i)) * magneticExtension K m (.inl ∘ (e ∘ u)) p
    rw [magneticExtension_spin,magneticExtension_spin]
    exact Color.kernel h.internal h.reconstruction.1 h.separated e s u p hp
  have hp (i : Fin 2) : Transports (magneticExtension K) (magneticExtension K)
      e (Color.coeff s) (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l))) := by
    have ht := hm _ (Fin.cons i (Fin.cons i l))
    rw [Fin.comp_cons,Fin.comp_cons] at ht
    exact ht
  have hs (p : Fin n → Fin 2) := Shear.single_of_scaling hν hS h A B p (p := (0,y)) hy
  refine tendsto_nhds_unique (hs l) (((hs (e ∘ l)).const_mul _).congr' ?_)
  filter_upwards [eventually_injective hy] with t ht
  exact (split_transport (Color.coeff_sq s) hp Δ B t A _ _ ht).symm

theorem single_even (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    {A : Tensor} (hA : A.IsSymm) (B : ℝ) (l : Fin n → Fin 2)
    (hy : Function.Injective (Gap.withCenter y)) :
    Shear.single K Δ B A l (0,-y) = Shear.single K Δ B A l (0,y) := by
  let L : Fin (n+1) → Fin 2 ⊕ Tensor := Fin.cons (.inr A) (.inl ∘ l)
  have he := Shear.Single.similar hν hS h B _ L (Gap.withCenter y) hy
    (-1) 0 1 (by simp) one_pos
  have ht : ScalarStressKernel.transform (-1:Tensor) ∘ L = L := by
    funext i
    cases hi : L i <;> simp [hi,ScalarStressKernel.transform]
  have hm : StressTensor.Primary.move (-1:Tensor) 0 1 ∘ Gap.withCenter y =
      Gap.withCenter (-y) := by
    funext i
    cases i using Fin.cases <;>
      simp [Gap.withCenter,StressTensor.Primary.move,Matrix.neg_mulVec,Matrix.one_mulVec]
  rw [ht,hm,Stress.Inversion.scaling,Real.one_rpow,one_mul] at he
  simp only [L,Gap.withCenter,Shear.Single.ordered_head,Shear.Single.head_eq_single,
    Shear.Single.symm_part hA] at he
  exact he

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
