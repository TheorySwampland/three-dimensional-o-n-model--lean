module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Price

/-! Use the item and mark accounting at the fixed slot cutoff. The width can vary throughout the closed unit interval. -/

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

def fixed (F : Frame κ) (w : Flow.Family) : Bill :=
  ⟨w.1,count w.2,Slot.size F w⟩

def cost (F : Frame κ) (k : ℕ) (D : ℝ) :=
  Bill.multiplier F.ratio.val F.cost k * Real.exp (max 0 D)

theorem cost_pos (F : Frame κ) (k : ℕ) (D : ℝ) : 0 < cost F k D :=
  mul_pos (Bill.multiplier_pos F.ratio.property F.cost k) (Real.exp_pos _)

theorem compare {c : ℝ} (h : Bill.Paid F.ratio.val F.cost K c (fixed F v) (fixed F w))
    (η : Wide) : |c| * Slot.price F η.val v ≤ K * Slot.price F η.val w := by
  have h₀ : η.val * (Slot.size F v - Slot.size F w) ≤
      max 0 (Slot.size F v - Slot.size F w) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) η.nonneg).trans
      (mul_le_of_le_one_left (le_max_left _ _) η.le_one)
  have he := (Real.exp_le_exp.mpr h₀)
  have hp := mul_nonneg (abs_nonneg c) (Bill.amp_pos F.ratio.property F.cost_pos (fixed F v)).le
  change |c| * ((fixed F v).amp F.ratio.val F.cost * Real.exp (η.val * Slot.size F v)) ≤
    K * ((fixed F w).amp F.ratio.val F.cost * Real.exp (η.val * Slot.size F w))
  rw [← mul_assoc,← mul_assoc K,← div_le_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub,
    ← mul_sub]
  exact (mul_le_mul_of_nonneg_left he hp).trans h

theorem payment {D c : ℝ} (h : Bill.Loss k n (D+n*2) (fixed F v) (fixed F w))
    (hc : |c| ≤ K * (F.ratio.val^3)^n) (hK : 0 ≤ K) (η : Wide) :
    |c| * Slot.price F η.val v ≤
      K * cost F k D * (1/4)^n * Slot.price F η.val w := by
  have hb : 0 < F.ratio.val := F.ratio.property
  have he : |c| ≤ K * (1/4)^n * (4 * F.ratio.val^3)^n := by
    rw [mul_assoc,← mul_pow,← mul_assoc (1/4),show (1/4:ℝ)*4 = 1 by norm_num,one_mul]
    exact hc
  have ht := Bill.Loss.pay F.ratio_ge F.cost_pos (by positivity) (by positivity) he h
    (by positivity) (markPrice_pay hb n)
  refine (compare ht η).trans_eq ?_
  unfold Bill.limit cost
  ring

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
