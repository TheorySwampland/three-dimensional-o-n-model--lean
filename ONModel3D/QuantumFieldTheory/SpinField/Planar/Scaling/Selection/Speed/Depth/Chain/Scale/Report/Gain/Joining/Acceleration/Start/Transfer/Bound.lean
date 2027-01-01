module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Vacuum

/-! A uniform bound for the retained arm and for its scalar subtraction, for either choice of terminal norm. -/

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

def capacity (F : Frame κ) (T : Tuning κ) (K : ℝ) :=
  max K (max (shootCost F T) (loneCost F * eraseCost F))

theorem capacity_pos (F : Frame κ) (T : Tuning κ) (K : ℝ) : 0 < capacity F T K :=
  (shootCost_pos F T).trans_le ((le_max_left ..).trans (le_max_right ..))

variable {p : Place}

theorem narrow (hf : Fit F) (hu : u ≤ 1) (h : Passage.Registered F u r X w q) :
    q.2.val ≤ 1/2 := by
  obtain ⟨x,_,hx⟩ := h.2
  linarith only [hx.narrow hf hu]

theorem basic_le (hf : Fit F) (T : Tuning κ) (hu : u ≤ 1)
    (h : Passage.Registered F u r X p.2.1 p.2.2)
    (ht : Terminal F K p.2) (j : Bool) (i : Fin F.ends.count) (n : ℕ) :
    |basic F j i (p,n)| ≤ capacity F T K := by
  rw [basic,abs_div,abs_mul,abs_of_pos (price_pos ..),abs_of_pos (carry_pos ..),
    div_le_iff₀ (carry_pos ..)]
  cases j
  · exact (shoot_price hf T (narrow hf hu h) i n p.2.1 p.1).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
        (Slot.price_pos ..).le)
  exact (charge_level (ht.add i n) p.1).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (price_pos ..).le)

theorem scalarCost_le (hf : Fit F) (T : Tuning κ)
    (ht : Terminal F K p.2) (j : Bool) (i : Fin F.ends.count) (n : ℕ) :
    |scalarCost F j i (p,n)| ≤ capacity F T K := by
  rw [scalarCost,abs_div,abs_mul,abs_of_pos (mul_pos (price_pos ..) (price_pos ..)),
    abs_of_pos (carry_pos ..),div_le_iff₀ (carry_pos ..)]
  cases j
  · rw [abs_neg]
    exact (product_price hf p.2.2 i n p.2.1 p.1).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..))
        (Slot.price_pos ..).le)
  exact (pair_level (ht.product i n) p.1).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (price_pos ..).le)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
