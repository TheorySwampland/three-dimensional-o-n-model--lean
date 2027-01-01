module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Read

/-! Charge the two static capped diagrams, or the padded inner response with the same static exterior. The inner price uses the narrow width. -/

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

open Start.Passage (pairCost pairCost_pos)

def padCost (F : Frame κ) :=
  Bill.limit F.ratio.val F.cost 1
    ((1 + fee F.ratio.val 1 1 (1/(1/8))) +
      Passage.extra F (capSize F) (F.ends.unit.val/8) + Passage.split F)
    ((1+1)+(1+capSize F)+3)

theorem padCost_pos (F : Frame κ) : 0 < padCost F :=
  mul_pos (mul_pos one_pos (Bill.multiplier_pos F.ratio.property _ _)) (Real.exp_pos _)

def padded (F : Frame κ) (p : Root) := pad (half F true p).1 (sphere F p)

theorem measurable_padded (F : Frame κ) : Measurable (padded F) :=
  measurable_pad.comp ((measurable_half F true).fst.prodMk (measurable_sphere F))

variable (hf : Fit F) (hw : Carrier F u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
    (hu : u ≤ 1) (ha : a₀.val ≤ p.1.val)

include hf hw hm hu ha

theorem cap_price (b : Pair F) :
    Slot.price F p.1.val (outer F b p) * Transfer.price F true a₀ (inner F b p) ≤
      pairCost F * Slot.price F p.1.val p.2.2 := by
  obtain ⟨i,hi⟩ := cut_at hf hw.1 hm
  exact (mul_le_mul_of_nonneg_left (Transfer.mono F ha _) (Slot.price_pos ..).le).trans
    (Passage.pair_price hi hf hw hu b.1 b.2 p.1)

theorem pad_price (b : Pair F) :
    Slot.price F p.1.val (outer F b p) * Transfer.price F true a₀ (padded F p) ≤
      padCost F * Slot.price F p.1.val p.2.2 := by
  obtain ⟨i,hi⟩ := cut_at hf hw.1 hm
  let s := markSphere F.ratio p.2.2 p.2.1
  have hn := (registration hf hw hm).2.narrow hf hu
  have hv := (seed_wide F.ratio.val s).replace F.ratio_ge (innerPart F.ratio.val s p.2.2)
  have hu' := Passage.replace_loss ((fits_inner hf b.2).wide hf (inner_size F b.2) s) hn
    (outerPart F.ratio.val F.ratio.property s p.2.2)
  have hl := (hv.add hu').trans (Passage.partition (hi.divide (by linarith only [hf.protect])) hn)
  exact (mul_le_mul_of_nonneg_left (Transfer.mono F ha _) (Slot.price_pos ..).le).trans
    (Passage.pair_compare p.1 (hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)))

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
