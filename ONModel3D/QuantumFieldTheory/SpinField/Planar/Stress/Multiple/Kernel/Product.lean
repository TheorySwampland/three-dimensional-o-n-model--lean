module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit

/-!
# Identities for ordered magnetic and stress arguments

The products agree before lattice approximation. In particular, two
new magnetic legs can precede the tensors or the old magnetic word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

open Fixed.Shell.Visitor (labels)
open Insertion.Radial (Index color dir)

variable (ν z Δ B)

private def integrand (r : ℝ) (j : ℕ) (σ : SpinConfiguration 2)
    (s : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n) : ℝ :=
  ∏ i, factor z Δ B r j (s i) (meshSite j (v i)) σ

private theorem kernel_eq {s : Fin n → Fin 2 ⊕ Tensor} {l : Fin m → Fin 2 ⊕ Tensor}
    {v : Config 2 n} {u : Config 2 m}
    (he : ∀ r j σ, integrand z Δ B r j σ s v = integrand z Δ B r j σ l u) :
    kernel ν z Δ B n s v = kernel ν z Δ B m l u := by
  unfold kernel read product
  refine congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun r =>
    congrArg (limUnder atTop) (funext fun j => ?_))
  exact integral_congr_ae (Eventually.of_forall (he r j))

private theorem integrand_cons (r : ℝ) (j : ℕ) (σ : SpinConfiguration 2)
    (s : Fin 2 ⊕ Tensor) (l : Fin n → Fin 2 ⊕ Tensor) (x : Point 2) (v : Config 2 n) :
    integrand z Δ B r j σ (Fin.cons s l) (Fin.cons x v) =
      factor z Δ B r j s (meshSite j x) σ * integrand z Δ B r j σ l v := by
  simp only [integrand,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

private theorem integrand_arrange (r : ℝ) (j : ℕ) (σ : SpinConfiguration 2)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) (x : Config 2 k) (y : Config 2 m) :
    integrand z Δ B r j σ (arrange A l) (Fin.append x y) =
      integrand z Δ B r j σ (.inr ∘ A) x * integrand z Δ B r j σ (.inl ∘ l) y := by
  simp only [integrand,arrange,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem kernel_cons (D : Tensor) (o : Point 2)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) (x : Config 2 k) (y : Config 2 m) :
    kernel ν z Δ B (k+m+1) (Fin.cons (.inr D) (arrange A l)) (Fin.cons o (Fin.append x y)) =
      kernel ν z Δ B (k+1+m) (arrange (Fin.cons D A) l) (Fin.append (Fin.cons o x) y) := by
  refine kernel_eq ν z Δ B fun r j σ => ?_
  rw [integrand_cons,integrand_arrange,integrand_arrange,Fin.comp_cons,integrand_cons,mul_assoc]

theorem kernel_pair (u : Index) (o : Point 2) (t : ℝ)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) (x : Config 2 k) (y : Config 2 m) :
    kernel ν z Δ B (k+m+2)
      (Fin.cons (.inl (color u)) (Fin.cons (.inl (color u)) (arrange A l)))
      (pair t (o,Fin.append x y) u) =
    kernel ν z Δ B (k+(m+2)) (arrange A (labels l u)) (Fin.append x (pair t (o,y) u)) := by
  refine kernel_eq ν z Δ B fun r j σ => ?_
  simp only [pair,labels,integrand_arrange,integrand_cons,Fin.comp_cons]
  ring

theorem product_spin (r : ℝ) (j : ℕ) (l : Fin n → Fin 2) (u : Fin n → Site) :
    product ν z Δ B r j (.inl ∘ l) u =
      (z (integerMesh j)).val ^ n * spinMoment ν l u := by
  unfold product spinMoment
  rw [← integral_const_mul]
  simp only [Function.comp_apply,factor,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

variable {ν z Δ}

theorem kernel_spin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n) (hy : Function.Injective y) :
    kernel ν z Δ B n (.inl ∘ l) y = K n l y := by
  have hv := spinKernelLimit_of_conformal hν hS h n l y hy integerMesh
    integerMesh_vanishing _ (tendsto_meshConfig y)
  have he (r : ℝ) : read ν z Δ B r n (.inl ∘ l) y = K n l y := by
    apply Tendsto.limUnder_eq
    exact hv.congr fun j => (product_spin ν z Δ B r j l (meshSite j ∘ y)).symm
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr fun r => (he r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
