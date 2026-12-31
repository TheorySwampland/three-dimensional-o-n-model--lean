module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Exact

/-! The support of the input graph may include unvisited letters.
Keep the set of visits separately and read only the exact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (tag chart Token measurable_tag measurable_chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

abbrev Mark (F : Frame κ) (u r : ℝ) (X : Finset Site) :=
  Finset Site × Fiber F u r X

def flag (F : Frame κ) (u r : ℝ) (X : Finset Site) (l : ℕ) :
    Submodule ℝ (N (Mark F u r X)) where
  carrier := {μ | ∀ f : Table.Map (Mark F u r X), (∀ w, w.1.card ≤ l → f w = 0) →
    N.eval (Mark F u r X) μ f = 0}
  zero_mem' := by intro f _; rw [map_zero,_root_.zero_apply]
  add_mem' := by
    intro μ ν hm hn f hf
    rw [map_add,_root_.add_apply,hm f hf,hn f hf,add_zero]
  smul_mem' := by
    intro a μ hm f hf
    rw [map_smul,_root_.smul_apply,hm f hf,smul_zero]

theorem flag_mono : Monotone (flag F u r X) :=
  fun _ _ h _ hm f hf => hm f fun _ hw => hf _ (hw.trans h)

def stamp (F : Frame κ) (u r : ℝ) (X Y : Finset Site) :
    Space F u r X →L[ℝ] N (Mark F u r X) :=
  N.reindex (fun w => (Y,w)) (measurable_const.prodMk measurable_id)

theorem stamp_bound : ‖stamp F u r X Y‖ ≤ 1 := N.norm_reindex_le _ _

theorem stamp_mem (h : Y.card ≤ l) (μ : Space F u r X) :
    stamp F u r X Y μ ∈ flag F u r X l := by
  intro f hf
  rw [stamp,N.eval_reindex]
  apply (congrArg (N.eval _ μ) (show N.pre (fun w => (Y,w))
    (measurable_const.prodMk measurable_id) f = 0 from
    Table.ext (fun w => by rw [N.pre_apply]; exact hf (Y,w) h))).trans
  exact map_zero _

def completeTag (w : Mark F u r X) : ℝ := if w.1 = X then 1 else 0

theorem measurable_completeTag :
    Measurable (completeTag (F := F) (u := u) (r := r) (X := X)) :=
  Measurable.ite (measurable_fst (measurableSet_singleton _)) measurable_const measurable_const

theorem completeTag_bound (w : Mark F u r X) : |completeTag w| ≤ 1 := by
  unfold completeTag
  split <;> norm_num

def project (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    N (Mark F u r X) →L[ℝ] Space F u r X :=
  N.push Prod.snd completeTag measurable_snd measurable_completeTag zero_le_one completeTag_bound

theorem project_bound : ‖project F u r X‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem project_zero {μ : N (Mark F u r X)} (hm : μ ∈ flag F u r X l) (hl : l < X.card) :
    project F u r X μ = 0 := by
  apply N.ext
  intro f
  rw [project,N.eval_push,map_zero,_root_.zero_apply]
  apply hm
  intro w hw
  have h : w.1 ≠ X := fun he => hl.not_ge (he ▸ hw)
  rw [N.pull_apply,completeTag,ite_eq_right h,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
