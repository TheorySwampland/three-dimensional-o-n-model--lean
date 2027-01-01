module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Read

/-! The interior scalar always receives the narrow price. Lowering that price only helps the two cost comparisons, irrespective of the side of the new point. -/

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

theorem split_left (hu : u ≤ 1) {a₀ : Wide} (ha : a₀.val ≤ p.1.val)
    (hi : p ∈ inside F) (b : Pair F) (j : Bool) :
    |splitRatio F j a₀ b true p| ≤ pairLimit F K := by
  have he := carry_pos F j p
  change |price F j p.1 (outer F b p) * price F true a₀ (pad (inner F b p) p.2.2) /
    carry F j p| ≤ _
  rw [abs_of_pos (div_pos (mul_pos (price_pos ..) (price_pos ..)) he),div_le_iff₀ he]
  refine (mul_le_mul_of_nonneg_left (mono F ha _) (price_pos ..).le).trans ?_
  cases j
  · obtain ⟨k,i,hs,_⟩ := h.cut hf hb
    have hh : p.2.2.2.val ≤ (F.gate (node p)).2.val :=
      (le_mul_of_one_le_left p.2.2.2.property.le (by norm_num : (1:ℝ) ≤ 8)).trans (h.gate_le hf hb)
    exact (Passage.pair_left hs hf h.registered.1 hu hi hh b.1 b.2 p.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) he.le)
  have ht := pair_level ((h.opening hb).splitPrice b.1 b.2 true hi) p.1
  rw [abs_neg,abs_one,one_mul,mul_comm (price ..)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left ..) he.le)

theorem split_right (hu : u ≤ 1) {a₀ : Wide} (ha : a₀.val ≤ p.1.val)
    (hi : p ∉ inside F) (b : Pair F) (j : Bool) :
    |splitRatio F j a₀ b false p| ≤ pairLimit F K := by
  have he := carry_pos F j p
  change |carry F j (nextOut F b p) * price F true a₀ (inner F b p) /
    carry F j p| ≤ _
  rw [abs_of_pos (div_pos (mul_pos (carry_pos ..) (price_pos ..)) he),div_le_iff₀ he]
  refine (mul_le_mul_of_nonneg_left (mono F ha _) (carry_pos ..).le).trans ?_
  cases j
  · obtain ⟨k,i,hs,_⟩ := h.cut hf hb
    have ho : (F.gate (node p)).2.val ≤ radius (p.2.2.1-(F.gate (node p)).1) := le_of_not_gt hi
    exact (Passage.pair_right hs hf h.registered.1 hu ho b.1 b.2 p.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) he.le)
  have ht := pair_level ((h.opening hb).splitPrice b.2 b.1 false hi) p.1
  rw [abs_neg,abs_one,one_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left ..) he.le)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
