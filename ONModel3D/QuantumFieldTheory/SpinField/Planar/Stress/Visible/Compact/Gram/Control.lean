module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Gram.Limit

/-!
# Packet bounds for a stress and its exterior magnetic word

At the chosen common wall radius the prediction of every slot is
bounded by a constant independent of the stress width and center.
Reflection transports the packet bounds without changing this cost.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram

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

open Visitor (Packet)

def place (x : Point 2) (y : Config 2 m) (j : ℕ) : Fin (m+1) → Site :=
  Fin.cons (Stencil.site (mesh j) x) (Stencil.site (mesh j) ∘ y)

def slots (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor)
    (l : Fin m → Fin 2) (t : ℝ) (j : ℕ) : Fin (m+1) → Observable :=
  Fin.cons (physical Δ B z (mesh j) (width t j) A) (Transfer.magnetic z (mesh j) l)

theorem placed (x : Point 2) (y : Config 2 m) :
    Tendsto (fun j => position (mesh j) ∘ place x y j) atTop (𝓝 (Fin.cons x y : Config 2 (m+1))) := by
  simp only [place, Stencil.position_cons]
  exact Stencil.tendsto_cons (Stencil.tendsto_site mesh_vanishing tendsto_const_nhds)
    (representatives mesh_vanishing y)

theorem exists_packet (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hA : A.IsSymm) (hd : 0 < d) (l : Fin m → Fin 2) (y : Config 2 m) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : Point 2,
      ∃ P : Packet id (Fin.cons x y) (constant m d) (constant m E),
        ∀ j, P.value j = block z Δ B A l x y t j := by
  obtain ⟨C,hC,hq⟩ := estimate hν hS h ht B hA hd
  obtain ⟨D,hD,hp⟩ := spin_of_twist hν hS h ht mesh (fun j => ⌊d * j⌋₊) d
    mesh_vanishing hd (PointSource.fraction_limit tendsto_id hd)
  refine ⟨max C D, by positivity, ?_⟩
  filter_upwards [hq] with t hq x
  let P : Packet id (Fin.cons x y) (constant m d) (constant m (max C D)) := {
    x := place x y
    q := fun j _ => ⌊d * j⌋₊
    X := slots z Δ B A l t
    place := placed x y
    rad := fun _ => PointSource.fraction_limit tendsto_id hd
    bounded := by
      refine Eventually.of_forall fun j i => ?_
      cases i using Fin.cases with
      | zero => exact IsBoundedObservable.of_continuous (Shell.Visitor.physical_continuous ..)
      | succ i => exact (coordinate_bounded 0 (l i)).smul (z (mesh j)).val
    support := by
      filter_upwards [hq] with j hj i
      cases i using Fin.cases with
      | zero =>
        exact (Shell.Visitor.physical_local ..).mono
          (Finset.coe_subset.mpr (Critical.Cut.box_subset hj.1))
      | succ i =>
        intro σ τ he
        simp only [slots, Fin.cons_succ, Transfer.magnetic, he 0 (mem_box_norm.mpr (by simp))]
    cost := by
      filter_upwards [hq,hp] with j hj hk i
      cases i using Fin.cases with
      | zero => exact hj.2.trans (le_max_left _ _)
      | succ i => exact (hk (l i)).trans (le_max_right _ _)
  }
  refine ⟨P,fun j => ?_⟩
  funext σ
  simp only [Packet.value_apply, P, block, slots, place, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Transfer.magnetic, QFTInfra.LatticeMaximalCorrelation.translate,
    spinWord, Function.comp_apply, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram
end
