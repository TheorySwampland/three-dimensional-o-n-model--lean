module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pane

/-! Read a marked sphere and choose its registration on the original graph, before either side is evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

def sphere (F : Frame κ) (p : Root) := markSphere F.ratio p.2.2 p.2.1

def label (F : Frame κ) (u r : ℝ) (X : Finset Site) (p : Root) :=
  Start.Contact.cell F u r X (slot p.2.2 p.2.1)

def index (p : Root) : Motor.Site' 1 := ((p.2.2,0),p.2.1)

def half (F : Frame κ) (k : Bool) (p : Root) := Motor.half F k (index p)

def inner (F : Frame κ) (b : Pair F) (p : Root) := Motor.capped F true b.1 (half F true p)

def outer (F : Frame κ) (b : Pair F) (p : Root) := Motor.capped F false b.2 (half F false p)

theorem measurable_index : Measurable index :=
  ((measurable_snd.comp measurable_snd).prodMk measurable_const).prodMk
    (measurable_fst.comp measurable_snd)

theorem measurable_sphere (F : Frame κ) : Measurable (sphere F) :=
  Motor.measurable_seam.comp measurable_index

theorem measurable_label (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    Measurable (label F u r X) :=
  by
    have h : Measurable (fun y : Flow.Family × ℕ => slot y.1 y.2) :=
      measurable_from_prod_countable_left (fun n => measurable_slot n)
    exact (Start.Contact.measurable_cell ..).comp (h.comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))

theorem measurable_half (F : Frame κ) (k : Bool) : Measurable (half F k) :=
  (Motor.measurable_half k).comp measurable_index

theorem measurable_inner (F : Frame κ) (b : Pair F) : Measurable (inner F b) :=
  (Motor.measurable_capped true b.1).comp (measurable_half F true)

theorem measurable_outer (F : Frame κ) (b : Pair F) : Measurable (outer F b) :=
  (Motor.measurable_capped false b.2).comp (measurable_half F false)

theorem registration (hf : Fit F) (hw : Carrier F u r X p.2.2)
    (hm : IsMark p.2.2 p.2.1) :
    label F u r X p ∈ X ∧ Passage.Kept F u r (label F u r X p) (sphere F p) := by
  obtain ⟨i,hi⟩ := slot_index hm
  obtain ⟨hx,he⟩ := Start.Contact.cell_inside hw i
  obtain ⟨h₁,_,h₂,_⟩ := (mark_at F.ratio hm).bounds (of_fit hf)
  rw [label,hi]
  rw [hi] at h₁ h₂
  rw [h₁] at he
  exact ⟨hx,(add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (of_fit hf).pos.le)).trans_lt he⟩

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
