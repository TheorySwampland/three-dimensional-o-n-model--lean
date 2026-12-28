module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Random
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Distance

/-! The posterior law of a long tuple is compared to its product
after separating just one report from all the others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior ProbabilityTheory
open scoped Classical

namespace Trim

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {T : Grid.Table I} {ν : Grid.Law} {n : ℕ} {M c B : ℝ}

def distance (T : Grid.Table I) (ν : Grid.Law)
    (i : Fin n → I) (b : Fin n → Axis) (k : Fin n) : ℝ :=
  ∫ x, Cluster.distance (Cluster.joint ν T.signal T.velocity (observed T x) i b) k
    ∂ν.toMeasure.prod (Grid.noise I)

theorem distance_nonneg (T : Grid.Table I) (ν : Grid.Law)
    (i : Fin n → I) (b : Fin n → Axis) (k : Fin n) : 0 ≤ distance T ν i b k :=
  integral_nonneg fun _ => tvDist_nonneg

theorem distance_test (ν : Grid.Law) {T : Ω → Grid.Table I} (hT : Grid.MeasurablePlan M T)
    (i : Fin n → I) (b : Fin n → Axis) (k : Fin n) :
    Gap.Report.Test (fun x => distance (T x) ν i b k) 2 := by
  let κ : Kernel (Ω × Sample I) (Cluster.Data n) :=
    ⟨fun x => Cluster.joint ν (T x.1).signal (T x.1).velocity (observed (T x.1) x.2) i b,
      measurable_joint ν (hT.comp measurable_fst) i b measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun x => Cluster.joint_probability ν
    (fixed_signal hT x.1) (fixed_velocity hT x.1) _ _ _⟩
  let μ := ν.toMeasure.prod (Grid.noise I)
  have hv := Cluster.distance_test κ k
  exact ⟨(hv.1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    fun x => (hv.comp (measurable_prodMk_left (x := x))).mean μ⟩

theorem far_derivative (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (T.signal u))
    (hV : ∀ i b a, Controlled ν c B (T.velocity i b a))
    (i : Fin n → I) (b : Fin n → Axis) (k : Fin n) :
    (∫ x, |derivative T ν n i b x| ∂ν.toMeasure.prod (Grid.noise I)) ≤
      meanPrice I I c B (distance T ν i b k) := by
  have hd := (Grid.dimension_pos I).le
  refine (Cluster.mean_distance hc hB hS hV i b k).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd (le_add_of_nonneg_right hd) 4)
      (Cluster.meanCost_pos hc hB).le) (Real.sqrt_nonneg _)

def far (T : Ω → Grid.Table I) (L : ℝ) (i : Fin n → I) : Prop :=
  Function.Injective i ∧ ∃ ω, ¬Chain.close (T ω) L n i

/-- The separated index depends on the tuple, before drawing the
parameters of the table. -/
def MeanFar (π : Measure Ω) (T : Ω → Grid.Table I) (ν : Grid.Law)
    (L : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin n → I, far T L i → ∃ k : Fin n, ∀ b,
    (∫ ω, distance (T ω) ν i b k ∂π) ≤ E

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
