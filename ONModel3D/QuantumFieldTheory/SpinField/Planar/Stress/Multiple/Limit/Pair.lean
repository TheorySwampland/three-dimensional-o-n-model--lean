module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Limit.Iterated

/-!
# Separation of the spectator word after opening the first tensor
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Fixed Fixed.Construction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

open Insertion.Radial (Index)
open Fixed.Shell.Visitor (labels)

variable {o : Point 2} {x : Config 2 k} {y : Config 2 m}

theorem cons_distinct (hi : Function.Injective (Fin.cons o (Fin.append x y))) :
    Function.Injective (Fin.append (Fin.cons o x) y) := by
  obtain ⟨ho,hxy⟩ := Fin.cons_injective_iff.mp hi
  obtain ⟨hx,hy,hd⟩ := Fin.append_injective_iff.mp hxy
  refine Fin.append_injective_iff.mpr ⟨Fin.cons_injective_iff.mpr ⟨?_,hx⟩,hy,?_⟩
  · rintro ⟨i,he⟩
    exact ho ⟨Fin.castAdd m i, (Fin.append_left x y i).trans he⟩
  · intro i j
    cases i using Fin.cases with
    | zero =>
      intro he
      exact ho ⟨Fin.natAdd k j,(Fin.append_right x y j).trans he.symm⟩
    | succ i => exact hd i j

theorem spacing_injective {a δ : ℝ} (hs : SpacingData a δ x y) :
    Function.Injective (Fin.append x y) := by
  have ha := hs.positive.trans_le hs.small
  refine Fin.append_injective_iff.mpr
    ⟨hs.centers.injective (by positivity),hs.points.injective hs.positive,?_⟩
  intro i j he
  have h := hs.cross i j
  simp [he,radius] at h
  linarith

theorem append_data {a : ℝ} (ha : 0 < a) (hs : Spaced (16*a) (Fin.append x y)) :
    SpacingData a a x y := by
  have hx : Fin.append x y ∘ Fin.castAdd m = x := funext (Fin.append_left x y)
  have hy : Fin.append x y ∘ Fin.natAdd k = y := funext (Fin.append_right x y)
  simpa only [hx,hy] using (hs.data ha)

theorem pair_distinct (hi : Function.Injective (Fin.cons o (Fin.append x y))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Index, Function.Injective (Fin.append x (pair t (o,y) i)) := by
  obtain ⟨a,ha,_,hs⟩ := compact_spaced (L := {Fin.append (Fin.cons o x) y})
    isCompact_singleton (by simpa using cons_distinct hi)
  have hd := append_data ha (hs _ rfl)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by positivity : 0 < 2*a))] with t ht ht' i
  have he := hd.shrink (lt_min ha ht) (min_le_left _ _)
  simpa only [Fin.tail_cons,Fin.cons_zero] using
    spacing_injective (he.step (min_le_right _ _) ht'.le i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
