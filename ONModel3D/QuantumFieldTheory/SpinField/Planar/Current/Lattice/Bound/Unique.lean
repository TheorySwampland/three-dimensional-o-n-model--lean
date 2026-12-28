module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit

/-!
# Uniform convergence and uniqueness of the mixed kernel

A limit along moving centers is uniform on compact sets of distinct
points. If all subsequential kernels agree there, the convergence holds
for the whole range of small spacings. The spin correlations always
agree with those of the given scaling limit.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {G H : Mixed} {n : ℕ}

theorem IsLimit.smooth (h : IsLimit ν z a G) (l : Fin n → Label) :
    ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x} :=
  fun y hy => (h.analytic n l y hy).contDiffAt.contDiffWithinAt

theorem IsLimit.along (h : IsLimit ν z a G) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsLimit ν z (a ∘ φ) G :=
  ⟨h.analytic, h.spin_linear, h.vector_linear, fun β hβ => h.converges (φ ∘ β) (hφ.comp hβ)⟩

/-- Values at moving centers determine the kernel at distinct points. -/
theorem IsLimit.tendsto (h : IsLimit ν z a G) (l : Fin n → Label) {y : Config 2 n}
    (hy : Function.Injective y) {x : ℕ → Fin n → Site}
    (hx : Tendsto (fun k => Stress.position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => latticeCorrelation ν (observable z) (a k) l (x k)) atTop (𝓝 (G n l y)) := by
  have ht := h.converges id tendsto_id n l [] x y hy hx
  rwa [one_mul] at ht

theorem IsLimit.unique (h : IsLimit ν z a G) (h' : IsLimit ν z a H) (ha : Vanishing a)
    (l : Fin n → Label) {y : Config 2 n} (hy : Function.Injective y) : G n l y = H n l y :=
  tendsto_nhds_unique (h.tendsto l hy (tendsto_cell ha tendsto_const_nhds))
    (h'.tendsto l hy (tendsto_cell ha tendsto_const_nhds))

theorem latticeCorrelation_spin (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) (x : Fin n → Site) :
    latticeCorrelation ν (observable z) b (spin ∘ l) x = (z b).val ^ n * spinMoment ν l x := by
  have he (σ : SpinConfiguration 2) (i : Fin n) :
      observable z b ((spin ∘ l) i) (x i) σ = (z b).val * (σ (x i)).val (l i) := by
    simp [observable, spin, spinValue, Pi.single_apply]
  simp only [latticeCorrelation, he, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, integral_const_mul, spinMoment]

/-- The words without currents reproduce the given magnetic kernel. -/
theorem IsLimit.magnetic (hG : IsLimit ν z a G) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y) :
    G n (spin ∘ l) y = K n l y := by
  have hx := tendsto_cell ha (tendsto_const_nhds (x := y))
  have ht := hG.tendsto (spin ∘ l) hy hx
  simp only [latticeCorrelation_spin] at ht
  exact tendsto_nhds_unique ht (spinKernelLimit_of_conformal hν hS h n l y hy a ha _ hx)

/-- Uniform convergence of all differences on separated compact sets. -/
theorem IsLimit.uniform (h : IsLimit ν z a G) (ha : Vanishing a) (l : Fin n → Label)
    (D : List (Fin n × Fin 3)) {A : Set (Config 2 n)} (hA : IsCompact A)
    (hi : ∀ x ∈ A, Function.Injective x) :
    TendstoUniformlyOn (fun k x => forwardDifferences (d := 2) (a k).val D
      (latticeCorrelation ν (observable z) (a k) l) (Scaling.Collision.cell (a k) ∘ x))
      (partialDerivatives D (G n l)) atTop A := by
  refine uniform_of_subsequence (a := a) (F := fun k => latticeCorrelation ν (observable z) (a k) l)
    (fun β hβ => ⟨id, tendsto_id, h.converges β hβ n l D⟩) ha ?_ hA hi
  exact (contDiffOn_derivatives (h.smooth l) D).continuousOn.mono fun x hx => hi x hx

/-- If the subsequential kernel is unique, no subsequence is needed. -/
theorem hasLatticeCorrelations_of_unique (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hu : ∀ a : ℕ → Spacing, Vanishing a → ∀ H : Mixed, IsLimit ν z a H →
      ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x → H n l x = G n l x) :
    HasLatticeCorrelations ν (observable z) G := by
  intro n l D A hA hi
  have hd (a : ℕ → Spacing) (ha : Vanishing a) (H : Mixed) (hH : IsLimit ν z a H)
      {y : Config 2 n} (hy : Function.Injective y) :
      partialDerivatives D (H n l) y = partialDerivatives D (G n l) y :=
    derivatives_eq_on_injective (hu a ha H hH n l) D hy
  have hv {β : ℕ → Spacing} (hβ : Tendsto β atTop atBot) : Vanishing β :=
    tendsto_spacing_zero.comp hβ
  refine uniform_of_subsequence (a := id) (F := fun b => latticeCorrelation ν (observable z) b l)
    (fun β hβ => ?_) tendsto_spacing_zero ?_ hA hi
  · obtain ⟨φ, hφ, H, hH⟩ := exists_limit hν hS h ht (hv hβ)
    refine ⟨φ, hφ.tendsto_atTop, fun x y hy hx => ?_⟩
    have hc := hH.converges id tendsto_id n l D x y hy hx
    rwa [hd _ ((hv hβ).comp hφ.tendsto_atTop) H hH hy] at hc
  · obtain ⟨β, hβ⟩ := exists_seq_tendsto (atBot : Filter Spacing)
    obtain ⟨φ, hφ, H, hH⟩ := exists_limit hν hS h ht (hv hβ)
    refine ((contDiffOn_derivatives (hH.smooth l) D).continuousOn.mono
      fun x hx => hi x hx).congr fun x hx => ?_
    exact (hd _ ((hv hβ).comp hφ.tendsto_atTop) H hH (hi x hx)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
