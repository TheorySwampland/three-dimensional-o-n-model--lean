module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Law
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Combined
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Bound
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic

/-! The first layer has an arbitrary probability law. On the
stationary second layer the rotated translation preserves the
probability and acts by pullback on complex square-integrable waves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] (β : ℝ)

abbrev Pair (N L : ℕ+) := Layer N L × Layer N L

abbrev law := μ.prod (Stationary.law N L β)

abbrev W := Lp ℂ 2 (law μ β)

def act (g : GroupO N) (y : Square L) : C(Pair N L, Pair N L) :=
  ⟨fun z => (z.1,Copy.combined g y z.2),
    continuous_fst.prodMk ((Copy.combined g y).continuous.comp continuous_snd)⟩

theorem act_apply (g : GroupO N) (y : Square L) (z : Pair N L) :
    act g y z = (z.1,Copy.combined g y z.2) := rfl

theorem act_one : ⇑(act (1 : GroupO N) (0 : Square L)) = id := by
  funext z
  rw [act_apply, Copy.combined_one, Copy.translate_zero]
  rfl

theorem act_mul (g h : GroupO N) (y z : Square L) :
    ⇑(act (g*h) (y+z)) = act h z ∘ act g y := by
  funext x
  simp only [act_apply, Function.comp_apply, Copy.combined_apply, mul_inv_rev,
    Spectral.turn_mul, add_comm y z, Copy.translate_add, Copy.translate_turn]

theorem continuous_act (y : Square L) : Continuous fun g : GroupO N => act g y := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hc := (Copy.continuous_combined N y).comp (continuous_fst.prodMk
    (continuous_snd.snd (X := GroupO N × Pair N L)))
  exact continuous_snd.fst.prodMk hc

theorem combined_preserving (g : GroupO N) (y : Square L) :
    MeasurePreserving (Copy.combined g y) (Stationary.law N L β) (Stationary.law N L β) :=
  Stationary.preserving β _ (Copy.combined_preserving g y) (Copy.kernel_combined β g y)

theorem preserving (g : GroupO N) (y : Square L) :
    MeasurePreserving (act g y) (law μ β) (law μ β) :=
  (MeasurePreserving.id μ).prod (combined_preserving β g y)

def U (g : GroupO N) (y : Square L) : Module.End ℂ (W μ β) :=
  Lp.compMeasurePreservingₗ ℂ (act g y) (preserving μ β g y)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
