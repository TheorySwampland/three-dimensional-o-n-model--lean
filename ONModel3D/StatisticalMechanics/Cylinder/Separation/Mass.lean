module

public import ONModel3D.StatisticalMechanics.Cylinder.Separation.Direction
import Mathlib.Tactic

/-! The bad event and the squared amplitude are invariant under
a common spin rotation. Their joint mass is the same before
and after fixing the first direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation

open MeasureTheory Filter Direction
open Cylinder.Frame
open Restriction (H)
open Vacuum (turn orthogonal)
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} {β m A b t : ℝ} {r : ℕ}

theorem bad_turn (g : GroupO N) (s v : Layer N L) :
    (turn L g s,turn L g v) ∈ bad N L m t ↔ (s,v) ∈ bad N L m t := by
  simp only [bad, Set.mem_ofPred_eq, mean_turn, ← map_sub, LinearIsometryEquiv.norm_map]

theorem mass_eq (N L : ℕ+) (β : ℝ) (r : ℕ) (m t : ℝ) :
    (∫ z in bad N L m t, Affinity.U N L β r z ^ 2 ∂Facing.reference N L β) =
      ∫ z in bad N L m t, Affinity.U N L β r z ^ 2 ∂Facing.independent N L β := by
  have hm := measurable_bad N L m t
  rw [← integral_indicator hm, ← integral_indicator hm]
  refine Facing.average β (((Affinity.U N L β r).continuous.pow 2).stronglyMeasurable.indicator hm)
    fun g s v => ?_
  by_cases he : (s,v) ∈ bad N L m t
  · rw [Set.indicator_of_mem ((bad_turn g s v).mpr he), Set.indicator_of_mem he,
      Affinity.U_turn]
  rw [Set.indicator_of_notMem (mt (bad_turn g s v).mp he), Set.indicator_of_notMem he]

theorem mass_le (hm : 0 < m) (g : GroupO N) (L : ℕ+) (β : ℝ) (r : ℕ) :
    (∫ z in (cap N L m (dist (column g) (north N)))ᶜ,
        Affinity.U N L β r z ^ 2 ∂Facing.reference N L β) ≤
      ∫ z in bad N L m (scale m * dist (column g) (north N)),
        Affinity.U N L β r z ^ 2 ∂Facing.independent N L β := by
  have hi : Integrable (fun z => Affinity.U N L β r z ^ 2) (Facing.reference N L β) :=
    ((Affinity.U N L β r).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← mass_eq]
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _) (outside hm g)

theorem lift_le
    (ht : (∫ z in bad N L m 0, Affinity.U N L β r z ^ 2 ∂Facing.independent N L β) ≤ A) :
    ‖Unitary.lift (Facing.law N L β) β (Affinity.U N L β r)‖ ≤ Real.sqrt A := by
  have hs : bad N L m 0 = Set.univ := Set.eq_univ_of_forall fun _ => Or.inr (norm_nonneg _)
  rw [← mass_eq,hs,setIntegral_univ] at ht
  exact Real.le_sqrt_of_sq_le (by rw [Unitary.norm_lift_sq]; exact ht)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation
end
