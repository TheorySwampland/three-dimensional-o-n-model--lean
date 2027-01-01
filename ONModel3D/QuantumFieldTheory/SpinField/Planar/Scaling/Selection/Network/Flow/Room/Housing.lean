module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Spacious
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Around
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Grain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Spot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A hull admits all exterior rings. Its scale also keeps the bulk integral and the selected point within the diagram budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

structure Housed (F : Frame κ) (N : Tuning κ) (w : Family) (s : Sphere) : Prop where
  proper : Proper F w
  power : ∃ p : ℤ, s.2.val = F.period^p
  inside : ∀ i, Inside F.protect F.ratio.val s (w.2 i)
  scale : w.1 ≠ 0 → s.2.val * F.ends.unit.val ≤ F.period^N.margin * breadth F.ratio.val w.2

theorem Housed.clearance (hc : Housed F N w s) (hf : Fit F)
    (hw : w.1 ≠ 0) (hy : ((w,s),y) ∈ F.bulkSet N) :
    Flow.clearance w y < 2 * F.period^N.hollow * s.2.val := by
  let i : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hw⟩
  have hu := (hc.inside i).small (of_fit hf)
  have hs : 0 < s.2.val := s.2.property
  have hm := le_mul_of_one_le_left hs.le (one_le_pow₀ (n := N.hollow) F.period_gt.le)
  have ht : radius (y-s.1) < s.2.val * F.period^N.hollow := hy.1
  refine (clearance_le y i).trans_lt (max_lt ?_ ?_)
  · linarith only [triangle y s.1 (w.2 i).center,radius_flip s.1 (w.2 i).center,hu,ht,
      (w.2 i).last_pos F.ratio_ge,hm]
  linarith only [(w.2 i).first_le F.ratio_ge,hu,radial_pos (w.2 i).center s.1,hs,hm]

namespace Spacious

variable (h : Spacious F N K) (hf : Fit F) (hw : w.1 ≠ 0) (hc : Housed F N w s)
include h hf hw hc

theorem bulk_bound (hy : ((w,s),y) ∈ F.bulkSet N) :
    clearance w y < extent F N * breadth F.ratio.val w.2 := by
  have hl : 2 * F.period^N.margin * F.period^N.hollow ≤ extent F N * F.ends.unit.val :=
    le_trans (by have := F.period_pos; gcongr; norm_num) h.size
  apply (hc.clearance hf hw hy).trans_le
  apply le_of_mul_le_mul_right _ F.ends.unit.property
  calc
    _ = (2*F.period^N.hollow) * (s.2.val * F.ends.unit.val) := mul_assoc _ _ _
    _ ≤ (2*F.period^N.hollow) * (F.period^N.margin * breadth F.ratio.val w.2) :=
      mul_le_mul_of_nonneg_left (hc.scale hw)
        (mul_nonneg zero_le_two (pow_pos F.period_pos _).le)
    _ = (2*F.period^N.margin*F.period^N.hollow) * breadth F.ratio.val w.2 := by ring
    _ ≤ (extent F N * F.ends.unit.val) * breadth F.ratio.val w.2 :=
      mul_le_mul_of_nonneg_right hl (breadth_nonneg _ _)
    _ = _ := mul_right_comm _ _ _

theorem bulk_mass : MassAt F N K w {y | ((w,s),y) ∈ F.bulkSet N}
    (expense F.ratio.val w.2) := h.ample.mass hw (fun _ hy => h.bulk_bound hf hw hc hy)

theorem bulk_price (hy : ((w,s),y) ∈ F.bulkSet N) :
    Charge F K 1 (pad w (F.around N.fine w y)) w :=
  h.ample.spot hw (h.bulk_bound hf hw hc hy).le

end Spacious

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
