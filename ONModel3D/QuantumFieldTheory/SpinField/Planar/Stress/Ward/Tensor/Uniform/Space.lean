module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Pair

/-!
# Separation for the two-width Ward integral

The first centre stays at the head of the passive word. The second
centre ranges over the compact support of the cutoff derivative.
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

def centres (y : Config 2 (n+1)) (x : Point 2) : Config 2 (2+n) :=
  Fin.append (Fin.cons (y 0) (fun _ : Fin 1 => x)) (Fin.tail y)

theorem continuous_centres (y : Config 2 (n+1)) : Continuous (centres y) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.addCases with
  | left j =>
    cases j using Fin.cases with
    | zero =>
      simp only [centres, Fin.append_left, Fin.cons_zero]
      exact continuous_const
    | succ j =>
      simp only [centres, Fin.append_left, Fin.cons_succ]
      exact continuous_id
  | right j =>
    simp only [centres, Fin.append_right]
    exact continuous_const

theorem injective_centres {y : Config 2 (n+1)} {x : Point 2}
    (hi : Function.Injective (Fin.cons x y)) : Function.Injective (centres y x) := by
  obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
  have h := hy
  rw [← Fin.cons_self_tail y, Fin.cons_injective_iff] at h
  refine Fin.append_injective_iff.mpr ⟨Fin.cons_injective_iff.mpr ⟨?_,?_⟩,h.2,?_⟩
  · rintro ⟨i,he⟩
    exact hx ⟨0,he.symm⟩
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro i j
    cases i using Fin.cases with
    | zero => exact fun he => h.1 ⟨j,he.symm⟩
    | succ i => exact fun he => hx ⟨j.succ,he.symm⟩

theorem injective_image {y : Config 2 (n+1)} {L : Set (Point 2)}
    (hi : ∀ x ∈ L, Function.Injective (Fin.cons x y)) :
    ∀ v ∈ centres y '' L, Function.Injective v := by
  rintro _ ⟨x,hx,rfl⟩
  exact injective_centres (hi x hx)

theorem pair_distinct {y : Config 2 (n+1)} {L : Set (Point 2)} (hL : IsCompact L)
    (hi : ∀ x ∈ L, Function.Injective (Fin.cons x y)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ L, ∀ i : Index,
      Function.Injective (Fin.cons x (pairPoints t y i)) := by
  obtain ⟨a,ha,_,hs⟩ := Multiple.compact_spaced
    (hL.image (continuous_centres y)) (injective_image hi)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by positivity : 0 < 2*a))] with t ht ht' x hx i
  have hd := Multiple.append_data ha (hs (centres y x) ⟨x,hx,rfl⟩)
  have he := hd.shrink (lt_min ha ht) (min_le_left _ _)
  have hu : Function.Injective (Fin.append (fun _ : Fin 1 => x) (pairPoints t y i)) := by
    simpa only [Fin.tail_cons, Fin.cons_zero, pairPoints] using
      Multiple.spacing_injective (he.step (min_le_right _ _) ht'.le i)
  obtain ⟨_,hp,hc⟩ := Fin.append_injective_iff.mp hu
  refine Fin.cons_injective_iff.mpr ⟨?_,hp⟩
  rintro ⟨j,hj⟩
  exact hc 0 j hj.symm

end Uniform

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction
end
