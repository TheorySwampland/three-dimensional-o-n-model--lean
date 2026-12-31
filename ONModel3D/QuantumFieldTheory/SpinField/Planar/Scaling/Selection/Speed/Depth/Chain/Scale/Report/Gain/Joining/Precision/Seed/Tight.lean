module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Single

/-! The selected source already fits in half a lattice spacing.
Enlarging before or after the product gives exactly the same
normal graph measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Source layout)
open Acceleration.Support (tensor Layout)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)

def tight : Source F (r/2) r θ V :=
  ⟨S.pos,le_rfl,S.small,S.protect,S.column⟩

theorem tight_product (e : Fin l ≃ ↥Y) (v : Fin l → V) :
    includeCell F r S.lower (Finset.Subset.refl Y) ((tight S).product e v) =
      S.product e v := by
  let d := tensor (fun _ : Fin l => unit F (r/2) r {0}) (fun i => S.column (e i).val (v i))
  apply N.ext
  intro f
  change N.eval _ (includeCell F r S.lower (Finset.Subset.refl Y)
    ((layout F S.pos le_rfl e).move θ S.protect S.small d)) f =
    N.eval _ ((layout F S.pos S.lower e).move θ S.protect S.small d) f
  rw [includeCell,N.eval_reindex,Layout.move,N.eval_push,Layout.move,N.eval_push]
  refine congrArg (N.eval _ d) (Table.ext fun w => ?_)
  rw [N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

theorem tight_chosen (h : Y.card = l) (v : Fin l → V) :
    includeCell F r S.lower (Finset.Subset.refl Y) ((tight S).chosen Y l h v) =
      S.chosen Y l h v := by
  cases l with
  | zero => exact tight_product S (Finset.equivFinOfCardEq h).symm v
  | succ k =>
    cases k with
    | zero =>
      let y := (Finset.equivFinOfCardEq h).symm 0
      let hy := Finset.singleton_subset_iff.mpr y.property
      let d := Acceleration.Start.move F (r/2) r y.val (S.column y.val (v 0))
      change includeCell F r S.lower (Finset.Subset.refl Y)
        (includeCell F r le_rfl hy
          (includeCell F r le_rfl (Finset.Subset.refl {y.val}) d)) =
        includeCell F r le_rfl hy
          (includeCell F r S.lower (Finset.Subset.refl {y.val}) d)
      rw [Acceleration.Start.include_refl]
      simp only [includeCell,N.reindex_comp]
      rfl
    | succ k => exact tight_product S (Acceleration.Register.sorted Y _ h) v

theorem include_trans {v z : ℝ} (hu : u ≤ v) (hv : v ≤ z)
    (hx : X ⊆ Y) (hy : Y ⊆ Z) (μ : Space F u r X) :
    includeCell F r hv hy (includeCell F r hu hx μ) =
      includeCell F r (hu.trans hv) (hx.trans hy) μ := by
  simp only [includeCell,N.reindex_comp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
