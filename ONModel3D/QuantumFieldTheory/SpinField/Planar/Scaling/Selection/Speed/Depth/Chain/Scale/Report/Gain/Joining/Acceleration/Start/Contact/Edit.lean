module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Placement

/-! The Borel point operation records both the cell and the exact replacement word. Clipping never changes an active output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

structure Setup (F : Frame κ) (T : Tuning κ) (u : ℝ) : Prop where
  ample : ∃ K, Ample F T K
  fit : Fit F
  templates : Slot.Placement F (1/3)
  small : u ≤ 1

def leg (w : Flow.Family) (m : ℕ) := slot w (Nat.pair m 0)

def entry (m : ℕ) (w : Flow.Family) := Flow.root w (leg w m)

theorem measurable_entry (m : ℕ) : Measurable (entry m) :=
  measurable_root.comp (measurable_id.prodMk (measurable_slot _))

def result (T : Tuning κ) (b : End F) (n m : ℕ) (w : Fiber F u r X) :
    Site × Fiber F u r X :=
  (cell F u r X (leg w.val m), Local.clip F u r X (output F T b n (entry m w.val)))

theorem measurable_result (T : Tuning κ) (b : End F) (n m : ℕ) :
    Measurable (fun w : Fiber F u r X => result T b n m w) :=
  ((measurable_cell F u r X).comp ((measurable_slot _).comp measurable_subtypeVal)).prodMk
    ((Local.measurable_clip ..).comp
      ((measurable_output F T b n).comp ((measurable_entry m).comp measurable_subtypeVal)))

namespace Setup

variable (p : Setup F T u) (b : End F) (n : ℕ)
include p

theorem support (w : Fiber F u r X) (hm : IsPoint w.val m) (hw : Carrier F u r Y w.val) :
    (result T b n m w).1 ∈ X ∧
    (result T b n m w).2.val = output F T b n (entry m w.val) ∧
    Carrier F u r Y (result T b n m w).2.val := by
  let a : Fin w.val.1 := ⟨m,hm.1⟩
  have he : leg w.val m = w.val.2 a := slot_eq w.val a 0
  have ha : (w.val.2 a).marks = 0 := he ▸ (show (leg w.val m).marks = 0 from hm.2)
  obtain ⟨_,hh⟩ := p.ample
  have hx := output_carrier hh p.fit p.templates w.property ha b n
  simp only [result,entry,he,Local.clip,dite_eq_left hx]
  exact ⟨(cell_inside w.property a).1,trivial,output_carrier hh p.fit p.templates hw ha b n⟩

theorem change_price (w : Fiber F u r X) (hm : IsPoint w.val m) (η : Wide)
    {c : ℝ} (hc : |c| ≤ K * (F.ratio.val^3)^n) (hK : 0 ≤ K) :
    |c| * Slot.price F η.val (result T b n m w).2.val ≤
      K * cost F (width F) (allowance F T) * (1/4)^n * Slot.price F η.val w.val := by
  let a : Fin w.val.1 := ⟨m,hm.1⟩
  have he : leg w.val m = w.val.2 a := slot_eq w.val a 0
  have ha : (w.val.2 a).marks = 0 := he ▸ (show (leg w.val m).marks = 0 from hm.2)
  obtain ⟨_,hh⟩ := p.ample
  obtain ⟨x,_,hx⟩ := w.property.2.2 a
  have hl : (w.val.2 a).first ≤ 1/2 := by
    have hb := mul_le_mul_of_nonneg_right p.fit.protect ((w.val.2 a).last_pos F.ratio_ge).le
    linarith only [hx,hb,p.small,(w.val.2 a).first_le F.ratio_ge,
      norm_nonneg ((w.val.2 a).center - r • embed x)]
  rw [(p.support b n w hm w.property).2.1,entry,he]
  exact payment (loss hh.margins p.fit w.property.1 ha hl b n) hc hK η

end Setup

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
