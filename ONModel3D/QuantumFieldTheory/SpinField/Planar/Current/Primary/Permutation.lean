module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Label

/-!
# Order of the insertions

Reordering a word of currents and spins only changes its listing, so
the mixed kernel is symmetric.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}

theorem Multi.comp_equiv {f : (Fin n → Label) → ℝ} (hf : Multi f) (π : Equiv.Perm (Fin n)) :
    Multi fun l => f (l ∘ π) := by
  constructor
  · intro l i
    have h := hf.spin_linear (l ∘ π) (π.symm i)
    simpa only [update_comp_equiv] using h
  · intro l i
    have h := hf.vector_linear (l ∘ π) (π.symm i)
    simpa only [update_comp_equiv] using h

/-- The kernel is symmetric in currents and spins together. -/
theorem kernel_permutation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : Fin n → Label) {x : Config 2 n} (hx : Injective x) (π : Equiv.Perm (Fin n)) :
    kernel K Δ B n (l ∘ π) (x ∘ π) = kernel K Δ B n l x := by
  refine Multi.ext ((kernel_multi K Δ B (x ∘ π)).comp_equiv π) (kernel_multi K Δ B x)
    (fun l hl => ?_) l
  obtain ⟨u, t, hu, hc, hs⟩ := exists_listing fun j => (hl j).unital
  rw [kernel_eq hν hS h ht B (listing l) hu t hc hs hx,
    kernel_eq hν hS h ht B ((listing l).trans π.symm) hu t (l := l ∘ π)
      (fun c => by simpa using hc c) (fun s => by simpa using hs s) (hx.comp π.injective)]
  congr 1
  funext k
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
