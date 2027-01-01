module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Bulk

/-! The auxiliary sphere in a newly registered cell is paid using the original capped clearance. The resulting estimate is independent of the number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)

variable {b : ℝ} {y : Space}

def overhead (F : Frame κ) (T : Tuning κ) (b : ℝ) :=
  1 + gapRate F.ratio.val * (Volume.unitVolume *
    (Real.log (2/b) + Real.log (bound F T*F.period) + 3))

def cost (F : Frame κ) (T : Tuning κ) (b : ℝ) := Start.Contact.cost F 1 (overhead F T b)

theorem cost_pos (F : Frame κ) (T : Tuning κ) (b : ℝ) : 0 < cost F T b :=
  Start.Contact.cost_pos ..

theorem anchor_gap (h : Size F u r b) (T : Tuning κ) (w : Flow.Family) (y : Space) :
    gaps (pad w (ball F T b w y)).2 2 ≤ gaps w.2 2 +
      Volume.unitVolume * (Real.log (2/b) + Real.log (bound F T*F.period) + 3) := by
  have hs := Local.tone_le F (bound_one F T) h.positive w y
  have hl := Local.tone_large F (bound_one F T) h.positive w y
  have ht := Local.anchor_gap (w := w) (y := WithLp.ofLp y)
    (a := tone F (bound F T) b w y) h.small hs
  have hp := (tone F (bound F T) b w y).property
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl ?_) le_rfl) Volume.unitVolume_pos.le))
  exact Real.log_le_log (div_pos (Local.cap_pos h.positive _ _) hp) ((div_le_iff₀ hp).mpr hl)

theorem loss (h : Size F u r b) (T : Tuning κ) (w : Flow.Family) (y : Space) :
    Bill.Loss 1 0 (overhead F T b)
      (Start.Contact.fixed F (pad w (ball F T b w y))) (Start.Contact.fixed F w) := by
  refine ⟨le_rfl,show w.1 ≤ w.1+1+1 by omega,?_,?_⟩
  · change count w.2 + 0 ≤ count (pad w (ball F T b w y)).2 + 1
    rw [count_pad]
    omega
  change Slot.size F (pad w (ball F T b w y)) ≤ Slot.size F w + _
  rw [Slot.size,Slot.size,count_pad,overhead,
    show ((pad w (ball F T b w y)).1:ℝ) = (w.1:ℝ)+1 by rw [pad_size,Nat.cast_add,Nat.cast_one]]
  linarith only [mul_le_mul_of_nonneg_left (anchor_gap h T w y) (gapRate_pos F.ratio.val).le]

theorem anchor_price (h : Size F u r b) (T : Tuning κ) (w : Flow.Family) (y : Space) (a : Wide) :
    Slot.price F a.val (pad w (ball F T b w y)) ≤ cost F T b * Slot.price F a.val w := by
  have ht := Start.Contact.compare ((loss h T w y).fixed F.ratio_ge F.cost_pos
    (show |(1:ℝ)| ≤ 1 by norm_num)) a
  simpa only [abs_one,one_mul,Bill.limit,cost,Start.Contact.cost] using ht

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
