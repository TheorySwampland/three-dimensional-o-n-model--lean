module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! A local diagram keeps every previously visited site, including a selected source whose graph happens to be empty. -/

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


abbrev Token (F : Frame κ) (u r : ℝ) (X : Finset Site) :=
  {w : Finset Site × Flow.Family // w.1 ⊆ X ∧ Carrier F u r w.1 w.2}

def tag (w : Token F u r X) := w.val.1

def chart (w : Token F u r X) : Fiber F u r X :=
  ⟨w.val.2,w.property.2.enlarge le_rfl w.property.1⟩

theorem measurable_tag : Measurable (tag (F := F) (u := u) (r := r) (X := X)) :=
  measurable_fst.comp measurable_subtypeVal

theorem measurable_chart : Measurable (chart (F := F) (u := u) (r := r) (X := X)) :=
  (measurable_snd.comp measurable_subtypeVal).subtype_mk

def entry (h : Y ⊆ X) (w : Fiber F u r Y) : Token F u r X := ⟨(Y,w.val),h,w.property⟩

theorem measurable_entry (h : Y ⊆ X) :
    Measurable (entry (F := F) (u := u) (r := r) h) :=
  (measurable_const.prodMk measurable_subtypeVal).subtype_mk

def deposit (F : Frame κ) (u r : ℝ) (h : Y ⊆ X) :
    Space F u r Y →L[ℝ] N (Token F u r X) :=
  N.reindex (entry h) (measurable_entry h)

theorem deposit_bound (h : Y ⊆ X) : ‖deposit F u r h‖ ≤ 1 := N.norm_reindex_le _ _

def grade (F : Frame κ) (u r : ℝ) (X : Finset Site) (l : ℕ) :
    Submodule ℝ (N (Token F u r X)) where
  carrier := {μ | ∀ f : Table.Map (Token F u r X), (∀ w, (tag w).card ≤ l → f w = 0) →
    N.eval (Token F u r X) μ f = 0}
  zero_mem' := by intro f _; rw [map_zero,_root_.zero_apply]
  add_mem' := by
    intro μ ν hm hn f hf
    rw [map_add,_root_.add_apply,hm f hf,hn f hf,add_zero]
  smul_mem' := by
    intro a μ hm f hf
    rw [map_smul,_root_.smul_apply,hm f hf,smul_zero]

theorem deposit_mem (h : Y ⊆ X) (μ : Space F u r Y) (hy : Y.card ≤ l) :
    deposit F u r h μ ∈ grade F u r X l := by
  intro f hf
  rw [deposit,N.eval_reindex,show N.pre (entry h) (measurable_entry h) f = 0 from
    Table.ext (fun x => by rw [N.pre_apply]; exact hf (entry h x) hy),map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
