module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Uniform.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head

/-!
# Uniform convergence of the passive tensor pair

The two stress positions are ordered with the passive tensor first
while the widths vary independently. The lattice integrand permits
the opposite order in the Ward integral. The inner limit retains the
uniform bound on the joint error for each integration point.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff
open Fixed.Shell.Visitor (labels)
open Insertion.Radial (Index coefficient color)
open Multiple.Expansion.Compact (packed)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {k m n : ℕ}

namespace Uniform

def tensors (A D : Tensor) : Fin 2 → Tensor :=
  Fin.cons A (fun _ : Fin 1 => D)

theorem double_arranged (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (A : Tensor) (l : Fin n → Fin 2) (y : Config 2 (n+1)) (D : Tensor)
    (x : Point 2) :
    double (Multiple.kernel ν z Δ B) A l y D x =
      Multiple.kernel ν z Δ B (2+n) (Multiple.arrange (tensors A D) l) (centres y x) := by
  obtain ⟨o,u,rfl⟩ : ∃ o u, y = Fin.cons o u := ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
  unfold double Multiple.kernel Multiple.read Multiple.product
  refine congrArg (limUnder (𝓝[>] (0 : ℝ))) (funext fun r =>
    congrArg (limUnder atTop) (funext fun j => ?_))
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [Fin.prod_univ_add (a := 2) (b := n), Fin.prod_univ_succ (n := n+1),
    Fin.prod_univ_succ (n := n), Fin.prod_univ_succ (n := 1), Fin.prod_univ_one]
  simp only [centres, tensors, Multiple.arrange, Function.comp_apply, Fin.tail_cons,
    Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ]
  ring

theorem one_split (K : Kernel 2) (Δ B : ℝ) (x : Point 2) (D : Tensor)
    (l : Fin m → Fin 2) (y : Config 2 m) (w : Fin 1 → ℝ) :
    splitStress (magneticExtension K) Δ B (w 0) D x (.inl ∘ l) y =
      Multiple.split K Δ B 1 (fun _ => D) (fun _ => x) w m l y := by
  rw [Multiple.split_formula, Multiple.split]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiple.split]
  have he : Fin.cons (.inl (color i)) (Fin.cons (.inl (color i))
      (Sum.inl (β := Tensor) ∘ l)) = Sum.inl ∘ labels l i := by
    rw [labels,Fin.comp_cons,Fin.comp_cons]
  rw [he,magneticExtension_spin]

theorem one_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ) (D : Tensor) (l : Fin m → Fin 2) {x : Point 2} {y : Config 2 m}
    (hi : Function.Injective (Fin.cons x y)) :
    Tendsto (fun w => Multiple.split K Δ B 1 (fun _ => Splitting.symmetricPart D)
      (fun _ => x) w m l y) (Multiple.positive 1)
        (𝓝 (word (Shear.Single.ordered K Δ B) D l (Fin.cons x y))) := by
  rw [word, Shear.Single.ordered_head]
  exact ((Shear.Single.head_limit hν hS h B (.inl ∘ l) hi D).comp
    (Multiple.coord_tendsto (0 : Fin 1))).congr (one_split K Δ B x _ l y)

theorem iterated {α : Type*} {L : Set α} {f : (Fin (k+1) → ℝ) → α → ℝ}
    {g : ℝ → α → ℝ} {q : α → ℝ}
    (hf : TendstoUniformlyOn f q (Multiple.positive (k+1)) L)
    (hg : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ L,
      Tendsto (fun w => f (Fin.cons t w) x) (Multiple.positive k) (𝓝 (g t x))) :
    TendstoUniformlyOn g q (𝓝[>] 0) L := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have ht := ((Multiple.cons_positive k).eventually
    (Metric.tendstoUniformlyOn_iff.mp hf (ε/2) (half_pos hε))).curry
  filter_upwards [ht,hg] with t ht hg x hx
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact le_of_tendsto ((tendsto_const_nhds (x := q x)).dist (hg x hx))
    (ht.mono fun _ hw => (hw x hx).le)

theorem joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Tensor) (l : Fin n → Fin 2) (y : Config 2 (n+1)) (D : Tensor)
    {L : Set (Point 2)} (hL : IsCompact L)
    (hi : ∀ x ∈ L, Function.Injective (Fin.cons x y)) :
    TendstoUniformlyOn (fun w x => Multiple.split K Δ B 2
        (Splitting.symmetricPart ∘ tensors A D) (Fin.cons (y 0) (fun _ : Fin 1 => x))
        w n l (Fin.tail y)) (double (Multiple.kernel ν z Δ B) A l y D)
      (Multiple.positive 2) L := by
  have hu := Multiple.derivatives hν hS h ht B (Splitting.symmetricPart ∘ tensors A D) l []
    (hL.image (continuous_centres y)) (injective_image hi)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with w hw x hx
  rw [double_arranged, Multiple.kernel_arrange hν hS h ht B _ _ (injective_centres (hi x hx))]
  have h₁ : centres y x ∘ Fin.castAdd n = Fin.cons (y 0) (fun _ : Fin 1 => x) :=
    funext (Fin.append_left _ _)
  have h₂ : centres y x ∘ Fin.natAdd 2 = Fin.tail y := funext (Fin.append_right _ _)
  simpa only [Fixed.derivatives, List.foldr_nil, packed, h₁, h₂] using
    hw (centres y x) ⟨x,hx,rfl⟩

end Uniform

/-- The passive tensor is recovered uniformly on a compact set disjoint
from the configuration. The tensor at the moving point can be arbitrary. -/
theorem pairWord_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Tensor) (hA : A.IsSymm) (l : Fin n → Fin 2) (y : Config 2 (n+1))
    (D : Tensor) {L : Set (Point 2)} (hL : IsCompact L)
    (hi : ∀ x ∈ L, Function.Injective (Fin.cons x y)) :
    TendstoUniformlyOn (fun t x => pairWord K Δ B t A l y D x)
      (double (Multiple.kernel ν z Δ B) A l y D) (𝓝[>] 0) L := by
  refine Uniform.iterated (k := 1) (Uniform.joint hν hS h ht B A l y D hL hi) ?_
  filter_upwards [Uniform.pair_distinct hL hi] with t hp x hx
  simp only [Uniform.tensors, Fin.comp_cons, Shear.Single.symm_part hA,
    Multiple.split, Fin.cons_zero, Fin.tail_cons, pairWord]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  exact (Uniform.one_limit hν hS h B D (labels l i) (hp x hx i)).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction
end
