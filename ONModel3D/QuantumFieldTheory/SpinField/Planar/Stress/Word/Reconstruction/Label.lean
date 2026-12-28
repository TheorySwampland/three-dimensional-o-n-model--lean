module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Kernel

/-! Label induction for all-mesh convergence of mixed reference readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Reconstruction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ}
  {l : Fin n → Fin 2 ⊕ Tensor} {a : ℕ → Spacing}

open QFTInfra.Lattice.MaximalCorrelation (translate)

theorem reference_permute (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (b : Spacing) (k : ℕ)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Fin n → Site) (π : Equiv.Perm (Fin n)) :
    word ν Δ B z D b k (referenceSlot ∘ (l ∘ π)) (x ∘ π) =
      word ν Δ B z D b k (referenceSlot ∘ l) x := by
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => Equiv.prod_comp π fun i =>
    reading Δ B z D b k (referenceSlot (l i)) (translate (x i) σ)

theorem Reads.spin (hK : ∀ n, HasSpinKernelLimit ν z K n)
    (hg : ∀ n (u : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ u) y = K n u y) (n : ℕ) (u : Fin n → Fin 2) :
    Reads ν Δ B z D G (.inl ∘ u) := by
  intro a ha x y hi hx
  rw [hg n u y hi]
  simpa only [word_reference_spin] using hK n u y hi a ha x hx

theorem Reads.permute (hp : ∀ n u (y : Config 2 n), Function.Injective y →
      ∀ π : Equiv.Perm (Fin n), G n (u ∘ π) (y ∘ π) = G n u y)
    (π : Equiv.Perm (Fin n)) (h : Reads ν Δ B z D G (l ∘ π)) :
    Reads ν Δ B z D G l := by
  intro a ha x y hi hx
  have hx' : Tendsto (fun k => position (a k) ∘ (x k ∘ π)) atTop (𝓝 (y ∘ π)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx (π i)
  have ht := h ha (fun k => x k ∘ π) (y ∘ π) (hi.comp π.injective) hx'
  simpa only [hp n l y hi π, reference_permute] using ht

theorem Reads.of_cons (A : Tensor)
    (h : ∀ {a : ℕ → Spacing}, Vanishing a → ∀ (x : ℕ → Site) (y : ℕ → Fin n → Site)
      (p : Point 2) (q : Config 2 n), Function.Injective (Fin.cons p q) →
      Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p) →
      Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q) →
      Tendsto (fun k => word ν Δ B z D (a k) k (referenceSlot ∘ Fin.cons (.inr A) l)
        (Fin.cons (x k) (y k))) atTop (𝓝 (G (n+1) (Fin.cons (.inr A) l) (Fin.cons p q)))) :
    Reads ν Δ B z D G (Fin.cons (.inr A) l) := by
  intro a ha x y hi hx
  have ht := h ha (fun k => x k 0) (fun k => Fin.tail (x k)) (y 0) (Fin.tail y)
    (by simpa only [Fin.cons_self_tail] using hi) (tendsto_pi_nhds.mp hx 0)
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx i.succ)
  simpa only [Fin.cons_self_tail] using ht

theorem referenceValue_of_reads (hr : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Reads ν Δ B z D G l) :
    ReferenceValue ν Δ B z D G :=
  fun n l => hr n l integerMesh_vanishing

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
