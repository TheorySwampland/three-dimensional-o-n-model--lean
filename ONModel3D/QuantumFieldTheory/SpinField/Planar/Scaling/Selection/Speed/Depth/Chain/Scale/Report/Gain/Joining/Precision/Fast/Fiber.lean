module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Size
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum directly over packets of each original size. Counting
their unions avoids any factor for the different ways of
ordering a family or splitting it into connected subfamilies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Finset
open Acceleration.Register (Cluster Packet size output title constant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n d : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset (Finset (Finset Site))}

open Acceleration.Register (fiber fiber_card mem_fiber)
open Acceleration.Cluster (Budget)

variable {w : Finset (Finset Site) → ℝ}

private theorem group (hs : ∀ D ∈ S, Cluster m H D ∧ y ∈ output m D)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t)
    (hw : ∀ D ∈ S, w D ≤ t * (C/q)^size D) (s : ℕ) :
    ∑ D ∈ S with size D = s, w D ≤ t*(ε/2) * (1/2)^s := by
  let V := S.filter (fun D => size D = s)
  have h₀ := hb.target
  by_cases hv : V.Nonempty
  · obtain ⟨D,hD⟩ := hv
    obtain ⟨hD,he⟩ := mem_filter.mp hD
    have hp : 0 < s := by
      rw [← he,← (hs D hD).1.1.support_card]
      exact card_pos.mpr (hs D hD).1.input.1
    have hh : V ⊆ fiber m H y s := by
      intro A hA
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      exact mem_fiber.mpr ⟨(hs A ha).1,(hs A ha).2,hb⟩
    have hC := zero_le_one.trans hb.input
    have hq := one_pos.trans_le hb.one
    calc
      _ ≤ ∑ _ ∈ V, t * (C/q)^s := sum_le_sum fun A hA =>
        (hw A (mem_filter.mp hA).1).trans_eq (by rw [(mem_filter.mp hA).2])
      _ = V.card * (t * (C/q)^s) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ constant m H ^ s * (t * (C/q)^s) :=
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hh)).trans
          (fiber_card m H y s)) (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm,mul_assoc t (ε/2)]
        exact mul_le_mul_of_nonneg_left (hb.small hp) ht
  rw [show S.filter (fun D => size D = s) = ∅ from not_nonempty_iff_eq_empty.mp hv,sum_empty]
  positivity

theorem packet_sum (hs : ∀ D ∈ S, Cluster m H D ∧ y ∈ output m D)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t)
    (hw : ∀ D ∈ S, w D ≤ t * (C/q)^size D) :
    ∑ D ∈ S, w D ≤ ε*t := by
  let N := S.sup size + 1
  have hm : ∀ D ∈ S, size D ∈ range N :=
    fun D hD => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := size) hD))
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (fun s _ => group hs hb ht hw s)).trans ?_
  rw [← mul_sum]
  have := hb.target
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le N)
    (by positivity : 0 ≤ t*(ε/2))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
