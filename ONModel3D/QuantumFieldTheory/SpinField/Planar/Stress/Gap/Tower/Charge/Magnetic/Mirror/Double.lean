module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Double.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Product

/-! # Simultaneous contraction of two stress tensors with arbitrary spectators -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror.Double

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Index)
open Multiple (pair arrange kernel split split_tendsto)
open Fixed.Shell.Visitor (labels)
open Construction (symmetricPart_of_symm)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ b : ℝ} {k m n : ℕ}
    {A D : Tensor} {x y : Point 2}

/-- Restrict the full orthant limit to equal first and second widths,
then send all remaining widths to zero first. -/
private theorem diagonal {f : (Fin (k+2) → ℝ) → ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f (Multiple.positive (k+2)) (𝓝 c))
    (hg : ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (fun w => f (Fin.cons t (Fin.cons t w)))
      (Multiple.positive k) (𝓝 (g t))) :
    Tendsto g (𝓝[>] 0) (𝓝 c) := by
  have hp : Tendsto (fun v : Fin (k+1) → ℝ => Fin.cons (v 0) v)
      (Multiple.positive (k+1)) (Multiple.positive (k+2)) :=
    (Multiple.cons_positive (k+1)).comp ((Multiple.coord_tendsto 0).prodMk tendsto_id)
  exact Multiple.iterated (hf.comp hp) hg

section
variable (ν z Δ b)

private theorem kernel_heads (A D : Tensor) (x y : Point 2)
    (P : Fin k → Tensor) (l : Fin m → Fin 2) (u : Config 2 k) (v : Config 2 m) :
    kernel ν z Δ b (k+m+2) (Fin.cons (.inr A) (Fin.cons (.inr D) (arrange P l)))
      (Fin.cons x (Fin.cons y (Fin.append u v))) =
    kernel ν z Δ b (k+2+m) (arrange (Fin.cons A (Fin.cons D P)) l)
      (Fin.append (Fin.cons x (Fin.cons y u)) v) := by
  refine Multiple.kernel_eq ν z Δ b fun r j σ => ?_
  simp only [Multiple.integrand_cons,Multiple.integrand_arrange,Fin.comp_cons,mul_assoc]

/-- Opening the first center first puts its pair behind the second pair
in the recursive formula. Commutation holds at every finite mesh. -/
private theorem kernel_slots (i j : Index) (t : ℝ) (x y : Point 2)
    (P : Fin k → Tensor) (l : Fin m → Fin 2) (u : Config 2 k) (v : Config 2 m) :
    kernel ν z Δ b (k+m+4) (colors i (colors j (arrange P l)))
      (slot x t i (slot y t j (Fin.append u v))) =
    kernel ν z Δ b (k+(m+4)) (arrange P (labels (labels l i) j))
      (Fin.append u (slot y t j (slot x t i v))) := by
  refine Multiple.kernel_eq ν z Δ b fun r p σ => ?_
  simp only [colors,slot,pair,labels,Multiple.integrand_cons,Multiple.integrand_arrange,Fin.comp_cons]
  ring

end

private theorem arranged (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (b : ℝ) (hA : A.IsSymm) (hD : D.IsSymm) (P : Fin k → Tensor) (l : Fin m → Fin 2)
    {u : Config 2 k} {v : Config 2 m}
    (hi : Function.Injective (Fin.cons x (Fin.cons y (Fin.append u v)))) :
    Tendsto (fun t => ∑ i : Index, ∑ j : Index,
      Insertion.Radial.coefficient Δ b t A i * Insertion.Radial.coefficient Δ b t D j *
        kernel ν z Δ b (k+m+4) (colors i (colors j (arrange P l)))
          (slot x t i (slot y t j (Fin.append u v))))
      (𝓝[>] 0) (𝓝 (kernel ν z Δ b (k+m+2)
        (Fin.cons (.inr A) (Fin.cons (.inr D) (arrange P l)))
        (Fin.cons x (Fin.cons y (Fin.append u v))))) := by
  have hc := centers hi
  rw [kernel_heads]
  refine diagonal (split_tendsto hν hS h ht b (Fin.cons A (Fin.cons D P)) l hc) ?_
  filter_upwards [opened hc] with t hp
  simp only [Fin.comp_cons,symmetricPart_of_symm hA,symmetricPart_of_symm hD,
    split,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum,← mul_assoc]
  refine tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => ?_
  rw [kernel_slots]
  exact (split_tendsto hν hS h ht b P (labels (labels l i) j) (hp i j)).const_mul _

open Construction.ContactGrid.Slice.Leg.Inner (liftPerm cons_perm)

/-- The two equal-width magnetic packets converge to the original two
stress insertions. The remaining labels may include further tensors. -/
theorem tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (b : ℝ) (hA : A.IsSymm) (hD : D.IsSymm) (l : Fin m → Fin 2 ⊕ Tensor)
    {v : Config 2 m} (hi : Function.Injective (Fin.cons x (Fin.cons y v))) :
    Tendsto (fun t => ∑ i : Index, ∑ j : Index,
      Insertion.Radial.coefficient Δ b t A i * Insertion.Radial.coefficient Δ b t D j *
        kernel ν z Δ b (m+4) (colors i (colors j l)) (slot x t i (slot y t j v)))
      (𝓝[>] 0) (𝓝 (kernel ν z Δ b (m+2)
        (Fin.cons (.inr A) (Fin.cons (.inr D) l)) (Fin.cons x (Fin.cons y v)))) := by
  obtain ⟨k,n,e,P,l',he⟩ := Multiple.order l
  have hn : k+n = m := by simpa using Fintype.card_congr e
  subst m
  have hp := hi.comp (liftPerm (liftPerm e)).injective
  simp only [cons_perm] at hp
  let u := (v ∘ e) ∘ Fin.castAdd n
  let w := (v ∘ e) ∘ Fin.natAdd k
  have hv : Fin.append u w = v ∘ e := Fin.append_castAdd_natAdd
  rw [← hv] at hp
  have hh := arranged hν hS h ht b hA hD P l' hp
  have h₀ := Multiple.kernel_reindex ν z Δ b
    (Fin.cons (.inr A) (Fin.cons (.inr D) l)) (Fin.cons x (Fin.cons y v))
    (liftPerm (liftPerm e))
  simp only [cons_perm] at h₀
  rw [hv,← he,h₀] at hh
  refine hh.congr fun t => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg
      (Insertion.Radial.coefficient Δ b t A i * Insertion.Radial.coefficient Δ b t D j * ·) ?_
  have h₄ := Multiple.kernel_reindex ν z Δ b
    (colors i (colors j l)) (slot x t i (slot y t j v))
    (liftPerm (liftPerm (liftPerm (liftPerm e))))
  simpa only [colors,slot,pair,cons_perm] using h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror.Double
end
