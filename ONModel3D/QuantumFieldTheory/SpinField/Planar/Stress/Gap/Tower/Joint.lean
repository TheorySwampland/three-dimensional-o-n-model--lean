module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Span
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Extension of a common extraction to arbitrary real combinations

Each finite word involves finitely many labels, even when the choice
of the combinations is made after extraction. The chart criterion
then recovers all lattice differences on the resulting label space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

open PointSource

variable {ι κ : Type} {Y : ι → PointSource n} {H : Collection ι}
    {L : κ → PointSource n} {l : Fin m → κ} {y : Config 2 m}

theorem expansion (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ι → PointSource n) (L : κ → PointSource n)
    (l : Fin m → κ) (c : Fin m → ι →₀ ℝ)
    (hc : ∀ i, (L (l i)).X = ∑ a ∈ (c i).support, c i a • (Y a).X)
    (j : ℕ) (x : Fin m → Site) :
    PointSource.reading ν L l j x =
      ∑ f ∈ Fintype.piFinset (fun i => (c i).support),
        (∏ i, c i (f i)) * PointSource.reading ν Y f j x := by
  classical
  have hi (f : Fin m → ι) : Integrable
      (fun σ => ∏ i, (Y (f i)).X j (QFTInfra.LatticeMaximalCorrelation.translate (x i) σ)) ν.toMeasure :=
    (Transfer.group_bounded (fun i => (Y (f i)).bounded j) x _).integrable ν
  simp only [PointSource.reading, Transfer.productWord, hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.prod_univ_sum, Finset.prod_mul_distrib]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  · exact fun f _ => (hi f).const_mul _

theorem dense_of_span (h : Joint ν Y H) (hn : Tendsto n atTop atTop)
    (hl : ∀ a, (L a).X ∈ span Y) (l : Fin m → κ) :
    Compact.OnDense (mesh ∘ n) (PointSource.reading ν L l) := by
  classical
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hl (l i))
  have h' (i : Fin m) : (L (l i)).X = ∑ a ∈ (c i).support, c i a • (Y a).X := (hc i).symm
  intro r hr
  let y := TopologicalSpace.denseSeq (Config 2 m) r
  have hx := Compact.representatives (mesh_vanishing.comp hn) y
  have ht := tendsto_finsetSum (Fintype.piFinset fun i => (c i).support)
    fun f _ => (h.tendsto f hr hx).const_mul (∏ i, c i (f i))
  exact (ht.congr fun j => (expansion ν Y L l c h' j _).symm).cauchySeq

theorem joint_of_span (h : Joint ν Y H) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : ∀ a, ∃ p : ℝ, (L a).Degree p)
    (hl : ∀ a, (L a).X ∈ span Y) :
    ∃ G : Collection κ, Joint ν L G := by
  choose p hp using hd
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  refine ⟨fun _ l => Compact.pointLimit (mesh ∘ n) (PointSource.reading ν L l), ?_, ?_⟩
  · exact fun {_} l {_} hy =>
      (dense_of_span h hn hl l).analytic (reading_charts hν ht hn hp l) ha hy
  exact fun {_} hβ {_} l I =>
    (dense_of_span h hn hl l).differences (reading_charts hν ht hn hp l) ha hβ I

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
