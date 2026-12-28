module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate

/-! The null divergence state annihilates every external magnetic word.
Magnification moves the resulting conservation law to any separated point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}
variable {n : ℕ} {x : Point 2} {y : Config 2 n}

def Conserved (K₀ : Kernel 2) (Δ B : ℝ) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {p : Point 2} {w : Config 2 m},
    Function.Injective (Fin.cons p w) → ∀ b : Fin 3,
    ∑ a, fderiv ℝ (fun z => Shear.single K₀ Δ B (part a b) l (z,w)) p (axis a) = 0

theorem conserved_of_tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hw : WeakTensor (magneticExtension K₀) Δ (tensor K₀ Δ B)) :
    Conserved K₀ Δ B := by
  intro m l p w hp b
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K₀ n l) x) hc
  obtain ⟨t,ht⟩ := exists_regular
  obtain ⟨r,hr,he⟩ := chart_size (L := {(p,w)}) isCompact_singleton
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hp)
  have hd := he (p,w) (Set.mem_singleton _)
  have hy : Good (inversion ∘ magnify r (p,w)) :=
    (external l (magnify_injective (p := (p,w)) hr (Fin.cons_injective_iff.mp hp).2) hd).good
  have hn := tensor_null hw hc hb (transverse_bound hc hb) ht
    (tensor_eigen hν hS h B ht.radius) (tensor_symmetric K₀ Δ B) (tensor_trace hν hS h B) l hy b
  unfold tensor at hn
  simp only [single_derivative hν hS h B _ l hp hr hd, ← Finset.mul_sum, hn, mul_zero]

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
