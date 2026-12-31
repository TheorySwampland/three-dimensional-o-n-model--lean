module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seed

/-! On a singleton, the first response is exactly the translated column. Lowering the exponential weight commutes with embedding the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


theorem include_refl (μ : Space F u r X) :
    includeCell F r le_rfl (Finset.Subset.refl X) μ = μ :=
  N.reindex_id _

theorem drop_include (h : η.val ≤ θ.val) (hv : u ≤ v) (hX : X ⊆ Y) (μ : Space F u r X) :
    drop F v r Y h (includeCell F r hv hX μ) =
      includeCell F r hv hX (drop F u r X h μ) := by
  apply N.ext
  intro f
  rw [drop,includeCell,N.eval_push,N.eval_reindex,N.eval_reindex,drop,N.eval_push]
  apply congrArg (N.eval _ μ)
  apply Table.ext
  intro x
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

namespace Source

variable (S : Source F u r θ V)

theorem seed_singleton (x : Site) (v : V) :
    select F u r {x} (S.seed {x} 1 (fun _ => v)) = S.place x v := by
  rw [S.seed_exact (Finset.card_singleton x)]
  have he (y : ↥({x} : Finset Site)) :
      includeCell F r (le_refl u) (Finset.singleton_subset_iff.mpr y.property)
        (S.place y.val v) = S.place x v := by
    rcases y with ⟨y,hy⟩
    obtain rfl := Finset.mem_singleton.mp hy
    exact include_refl _
  exact he ((Finset.equivFinOfCardEq (Finset.card_singleton x)).symm 0)

theorem seed_origin (h : η.val ≤ θ.val) (v : V) :
    drop F u r {0} h (select F u r {0} (S.seed {0} 1 (fun _ => v))) =
      includeCell F r S.lower (Finset.Subset.refl {0})
        (drop F (r/2) r {0} h (S.column 0 v)) := by
  rw [seed_singleton,place,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    move_zero,drop_include]

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
