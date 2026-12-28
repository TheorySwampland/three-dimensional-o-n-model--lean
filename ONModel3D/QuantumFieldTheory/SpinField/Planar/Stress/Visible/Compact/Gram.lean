module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Gram.Control

/-!
# Uniform plane Gram bound with a single stress in each word

Choose the comparison radius from the compact set of doubled centers.
Pass to the lattice limit separately at each fixed width. The resulting
bound is independent of the width and the position on the compact set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Shell.Visitor (labels points sites physical)
open Insertion.Radial (Index dir)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open Sphere (planeMirror level)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B ρ d t : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {A : Tensor} {L : Set (Point 2)}

theorem plane_gram (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hρ : 0 < ρ) (l : Fin m → Fin 2) (hy : Function.Injective y)
    (hy' : ∀ i, ρ/2 < y i 0) (hL : IsCompact L)
    (hi : ∀ x ∈ L, ρ/2 < x 0 ∧ ∀ i, x ≠ y i) (hA : A.IsSymm) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ L,
      |∑ i : Index, ∑ j : Index,
        Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) A i *
        Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) A j *
        K ((m+2)+(m+2)) (Fin.append (labels l i) (labels l j))
          (Fin.append (planeMirror ρ ∘ points t (x,y) i) (points t (x,y) j))| ≤ C := by
  obtain ⟨d,hd,hsep⟩ := Gram.common hy hy' hL hi
  obtain ⟨C,hC,hc⟩ := productControl hν ht
  obtain ⟨E,hE,hp⟩ := Gram.exists_packet hν hS h ht B hA hd l y
  let T := ∏ i, Gram.constant m E i
  have hT : 0 < T := Finset.prod_pos fun _ _ => hE
  refine ⟨C ^ ((m+1)+(m+1)) * (T*T), by positivity, ?_⟩
  filter_upwards [hp, Gram.expanded hy hy' hL hi, self_mem_nhdsWithin] with t he hready ht x hx
  obtain ⟨P,hP⟩ := he x
  have hq := (P.reflected tendsto_id hρ).pairing_bound P hc hC tendsto_id
    (fun i => by
      cases i using Fin.addCases <;> simpa only [Fin.append_left, Fin.append_right,
        Gram.constant] using hd) (hsep x hx)
  have hlim := Gram.product_limit (spinKernelLimit_of_conformal hν hS h) hρ ht l (hready x hx)
    Δ B A
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [hq] with j hj
  simpa only [pairing, Visitor.Packet.value_reflected, hP, id_eq, Gram.product, Gram.mirror]
    using! hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
