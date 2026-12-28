module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit

/-! Recover every reference word by induction on the number of tensor slots. -/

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

/-- The local estimate needed at each induction step. Every spectator
is already a reference reading. -/
def Approximates (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) : Prop :=
  ∀ {m : ℕ} {a : ℕ → Spacing} {x : ℕ → Site} {y : ℕ → Fin m → Site}
    {p : Point 2} {q : Config 2 m}, Vanishing a →
    Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p) →
    Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q) →
    Function.Injective (Fin.cons p q) →
    ∀ (A : Tensor), A.IsSymm → ∀ l : Fin m → Fin 2 ⊕ Tensor,
      Stable D a (growing ν Δ B z D a A l x y) (fixed ν Δ B z D a A l x y)

theorem Reads.tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hc : Approximates ν Δ B z D)
    (ih : ∀ i : Fin 2, Reads ν Δ B z D G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (A : Tensor) (hg : ∀ (p : Point 2) (q : Config 2 n), Function.Injective (Fin.cons p q) →
      Tendsto (split G Δ B (Splitting.symmetricPart A) p l q) (𝓝[>] 0)
        (𝓝 (G (n + 1) (Fin.cons (.inr A) l) (Fin.cons p q)))) :
    Reads ν Δ B z D G (Fin.cons (.inr A) l) := by
  apply Reads.of_cons
  intro b hb x y p q hi hx hy
  have hs := hc hb hx hy hi _ (Splitting.symmetricPart_symm A) l
  have hl := (rows hν hS h hD ih hb hx hy hi _).limit hb hs (hg p q hi)
  rw [fixed_symmetric] at hl
  exact hl

/-- The magnetic kernel, point splitting, permutation invariance and the
polarization law determine all mixed reference readings. -/
theorem reads_of_splitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hc : Approximates ν Δ B z D)
    (hm : ∀ n (u : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ u) y = K n u y)
    (hp : ∀ n u (y : Config 2 n), Function.Injective y →
      ∀ π : Equiv.Perm (Fin n), G n (u ∘ π) (y ∘ π) = G n u y)
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Reads ν Δ B z D G l :=
  Splitting.induction (fun _ u => Reads ν Δ B z D G u)
    (Reads.spin (spinKernelLimit_of_conformal hν hS h) hm)
    (fun _ _ π => Reads.permute hp π)
    (fun _ _ A ih => Reads.tensor hν hS h hD hc ih A
      (fun _ _ hi => split_limit hg hs hi A _))

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
