module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Next

/-! Opening the first blocked mark removes exactly one factor from the marked price. The padded ratio pays the drop on both domains. -/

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

open Passage (SiteOpen Registered)

variable {p : Place} (h : SiteOpen F K u r X (n+1) p.2.1 p.2.2)
    (hf : Fit F) (hb : p ∈ blocked F)

include h hf hb

theorem dropped_marks (c : ℝ) :
    c * amount c (dropped F p).2.1 = amount c p.2.1 := by
  obtain ⟨k,i,hs,_⟩ := h.cut hf hb
  let s := F.gate (node p)
  change c * amount c (unmark F.ratio.val F.ratio.property s p.2.1) = _
  rw [amount,amount,← pow_succ',unmark,count_join]
  exact congrArg (c^·) hs.count

theorem split_marks (b : Pair F) (c : ℝ) :
    c * (amount c (inner F b p) * amount c (outer F b p)) = amount c p.2.1 := by
  obtain ⟨k,i,hs,_⟩ := h.cut hf hb
  rw [inner,outer,Frame.closed,Frame.closed,amount,amount,amount,count_join,count_join,
    Pattern.count_at,Pattern.count_at,add_zero,
    add_zero,← pow_add,← pow_succ']
  exact congrArg (c^·) hs.count

theorem dropRatio_le (j : Bool) : |dropRatio F j p| ≤ dropLimit F K := by
  have he := carry_pos F j p
  rw [dropRatio,abs_of_pos (div_pos (carry_pos ..) he),div_le_iff₀ he]
  cases j
  · obtain ⟨k,i,hs,_⟩ := h.cut hf hb
    exact (Passage.drop_pad hs p.2.2 p.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) he.le)
  have ht := charge_level (h.opening hb).dropPrice p.1
  rw [abs_one,one_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left ..) he.le)

theorem bypass_exact (j : Bool) (f : Table.Map Place) :
    bypass F j K f p = dropRatio F j p * f (dropped F p) :=
  pull_exact (dropLimit_pos F K).le (dropRatio_meas ..) (measurable_dropped F) f p
    (dropRatio_le h hf hb j)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
