module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Depth

/-! Each template leg receives the same two signed endpoint corrections as an original magnetic point. -/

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

namespace Tip

open Start.Contact (entry End Index Setup output sign)
open Transfer (Map Normal)
abbrev Step := Root × ℕ

variable {d : ℕ} {i : End F} {f : Table.Map Flow.Family} {z : Table.Map (Index d)}

def start (p : Root) := Start.Contact.entry p.2.1 p.2.2

theorem measurable_start : Measurable start := by
  have h : Measurable (fun x : Flow.Family × ℕ => Start.Contact.entry x.2 x.1) :=
    measurable_from_prod_countable_left Start.Contact.measurable_entry
  exact h.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))

def target (T : Tuning κ) (i : End F) (p : Step) :=
  output F T i p.2 (start p.1)

theorem measurable_target (T : Tuning κ) (i : End F) : Measurable (target T i) :=
  measurable_from_prod_countable_left fun n =>
    (Start.Contact.measurable_output F T i n).comp measurable_start

def sample (j : Fin d) (p : Step) : Index d := (p.2,(start p.1).2.2,j)

theorem measurable_sample (j : Fin d) : Measurable (sample j) := by
  have h : Measurable (fun x : Flow.Rooted => x.2.2) := measurable_snd.comp measurable_snd
  exact measurable_snd.prodMk ((h.comp (measurable_start.comp measurable_fst)).prodMk measurable_const)

def scale (i : End F) (c : ℝ) (n : ℕ) := sign i * (2 * F.ratio.val * c⁻¹)^n

def charge (T : Tuning κ) (i : End F) (c : ℝ) (p : Step) :=
  scale i c p.2 * Slot.price F p.1.1.val (target T i p) /
    Slot.price F p.1.1.val p.1.2.2

theorem measurable_charge (T : Tuning κ) (i : End F) (c : ℝ) :
    Measurable (charge T i c) :=
  (((measurable_from_nat (f := scale i c)).comp measurable_snd).mul
    (Transfer.price_meas F false (measurable_fst.comp measurable_fst)
      (measurable_target ..))).div
    (Transfer.price_meas F false (measurable_fst.comp measurable_fst)
      ((measurable_snd.comp measurable_snd).comp measurable_fst))

def cost (F : Frame κ) (T : Tuning κ) :=
  Start.Contact.cost F (Start.Contact.width F) (Start.Contact.allowance F T)

theorem cost_pos (F : Frame κ) (T : Tuning κ) : 0 < cost F T :=
  Start.Contact.cost_pos ..

end Tip

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
