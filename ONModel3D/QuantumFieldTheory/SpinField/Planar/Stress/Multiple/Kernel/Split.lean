module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Limit.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Rotation

/-!
# The tensor reading with ordered spectators

The new pair is varied while all spectator widths are still positive.
An inner limit then contracts these spectator pairs.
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
open Expansion.Compact (packed)

theorem split_formula (G : ScalarStressKernel 2 (Fin 2)) (Δ B t : ℝ) (A : Tensor)
    (o : Point 2) (s : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n) :
    splitStress G Δ B t A o s v =
      ∑ i : Index, Insertion.Radial.coefficient Δ B t A i *
        G (n+2) (Fin.cons (.inl (color i)) (Fin.cons (.inl (color i)) s)) (pair t (o,v) i) := by
  simp only [splitStress,Fintype.sum_prod_type,Insertion.Radial.coefficient,
    Insertion.Radial.amplitude,color,pair,dir,Finset.mul_sum,mul_assoc]

theorem split_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    {x : Config 2 k} {y : Config 2 m} (hi : Function.Injective (Fin.append x y)) :
    Tendsto (fun w => split K Δ B k (Splitting.symmetricPart ∘ A) x w m l y)
      (positive k) (𝓝 (kernel ν z Δ B (k+m) (arrange A l) (Fin.append x y))) := by
  have hx : Fin.append x y ∘ Fin.castAdd m = x := funext (Fin.append_left x y)
  have hy : Fin.append x y ∘ Fin.natAdd k = y := funext (Fin.append_right x y)
  rw [kernel_arrange hν hS h ht B A l hi]
  have hp := packed_tendsto hν hS h ht B (Splitting.symmetricPart ∘ A) l hi
  simpa only [packed,hx,hy] using hp

theorem split_arranged (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    {o : Point 2} {x : Config 2 k} {y : Config 2 m}
    (hi : Function.Injective (Fin.cons o (Fin.append x y))) (D : Tensor) (hD : D.IsSymm) :
    Tendsto (fun t => splitStress (kernel ν z Δ B) Δ B t D o (arrange A l) (Fin.append x y))
      (𝓝[>] 0) (𝓝 (kernel ν z Δ B (k+m+1) (Fin.cons (.inr D) (arrange A l))
        (Fin.cons o (Fin.append x y)))) := by
  rw [kernel_cons]
  refine iterated (split_tendsto hν hS h ht B (Fin.cons D A) l (cons_distinct hi)) ?_
  filter_upwards [pair_distinct hi] with t hp
  rw [split_formula]
  simp only [Fin.comp_cons, symmetricPart_of_symm hD, split, Fin.cons_zero,
    Fin.tail_cons]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  rw [kernel_pair]
  exact (split_tendsto hν hS h ht B A (labels l i) (hp i)).const_mul _

open Fixed.Construction.ContactGrid.Slice.Leg.Inner (liftPerm cons_perm)

theorem split_reindex (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B t : ℝ) (D : Tensor) (o : Point 2)
    (s : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n) (e : Equiv.Perm (Fin n)) :
    splitStress (kernel ν z Δ B) Δ B t D o (s ∘ e) (v ∘ e) =
      splitStress (kernel ν z Δ B) Δ B t D o s v := by
  rw [split_formula,split_formula]
  refine Finset.sum_congr rfl fun i _ => congrArg (Insertion.Radial.coefficient Δ B t D i * ·) ?_
  have he := kernel_reindex ν z Δ B
    (Fin.cons (.inl (color i)) (Fin.cons (.inl (color i)) s)) (pair t (o,v) i)
      (liftPerm (liftPerm e))
  simpa only [pair,cons_perm] using he

/-- Contracting another pair into any ordered collection of tensors
and spins gives the same kernel. -/
theorem kernel_splitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) : HasPointSplitting (kernel ν z Δ B) Δ B := by
  intro n s v o hi D hD
  obtain ⟨k,m,e,A,l,he⟩ := order s
  have hn : k + m = n := by simpa using Fintype.card_congr e
  subst n
  have hp := hi.comp (liftPerm e).injective
  rw [cons_perm] at hp
  let x := (v ∘ e) ∘ Fin.castAdd m
  let y := (v ∘ e) ∘ Fin.natAdd k
  have hv : Fin.append x y = v ∘ e := Fin.append_castAdd_natAdd
  rw [← hv] at hp
  have hh := split_arranged hν hS h ht B A l hp D hD
  rw [hv,← he,← cons_perm e (.inr D) s,← cons_perm e o v,kernel_reindex] at hh
  exact hh.congr (fun t => split_reindex ν z Δ B t D o s v e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
