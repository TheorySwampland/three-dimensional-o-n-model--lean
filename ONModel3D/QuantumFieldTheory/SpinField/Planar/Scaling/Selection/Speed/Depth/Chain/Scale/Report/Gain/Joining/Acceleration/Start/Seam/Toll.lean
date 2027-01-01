module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Unit

/-! The factor used to invert the length average is paid by the mark discount already present in the endpoint price. -/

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

variable {d : ℕ} {i : End F} {f : Table.Map Flow.Family} {z : Table.Map (Index d)}

theorem scale_bound (i : End F) (hc : 1 ≤ c) (n : ℕ) :
    |scale i c n| ≤ 2^n * (F.ratio.val^3)^n := by
  have h : 0 < F.ratio.val := F.ratio.property
  have h₀ : 0 < c := one_pos.trans_le hc
  rw [scale,abs_mul,Start.Contact.abs_sign,one_mul,abs_of_pos (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hc)).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ F.ratio_ge (by decide : 3 ≠ 0)) (by norm_num))) _

theorem charge_bound (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (i : End F) (hc : 1 ≤ c) (n : ℕ) :
    |charge T i c (p,n)| ≤ cost F T := by
  let w : Fiber F u r X := ⟨_,hw⟩
  have h := hs.change_price i n w hm p.1 (scale_bound i hc n) (by positivity)
  rw [(hs.support i n w hm hw).2.1] at h
  rw [charge,abs_div,abs_mul,abs_of_pos (Slot.price_pos ..),abs_of_pos (Slot.price_pos ..),
    div_le_iff₀ (Slot.price_pos ..)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Slot.price_pos ..).le)
  have he : (2:ℝ)^n * (1/4)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (cost_pos F T).le he

theorem carrier (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (i : End F) (n : ℕ) :
    Carrier F u r X (target T i (p,n)) := by
  let w : Fiber F u r X := ⟨_,hw⟩
  have hv := hs.support i n w hm hw
  have he := hv.2.2
  rw [hv.2.1] at he
  exact he

theorem added (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (i : End F) (n : ℕ) :
    count (target T i (p,n)).2 = count p.2.2.2 + n := by
  let w : Fiber F u r X := ⟨_,hw⟩
  have hv := hs.depth i n w hm
  rw [Local.Row.depth,Local.Row.depth,(hs.support i n w hm hw).2.1] at hv
  exact hv

end Tip

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
