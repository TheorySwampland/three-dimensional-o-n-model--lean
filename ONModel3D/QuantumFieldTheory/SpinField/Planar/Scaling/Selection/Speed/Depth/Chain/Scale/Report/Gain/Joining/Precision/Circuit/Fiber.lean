module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Size

/-! Sum the actual distribution of parent marks before applying the fixed packet budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Register (Packet size constant)
open Draw (Marked Mark output price price_nonneg)
open Cluster (Budget)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset Marked} {w : Marked → ℝ}

private theorem fixed_size (hs : ∀ p ∈ S, Draw.Cluster m H p.2 ∧ y ∈ output m p.2)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t)
    (hw : ∀ p ∈ S, w p ≤ Draw.price p.1 * (t * (C/q)^size p.1)) (s : ℕ) :
    ∑ p ∈ S with size p.1 = s, w p ≤ t*(ε/2) * (1/2)^s := by
  let V := S.filter (fun p => size p.1 = s)
  have h₀ := hb.target
  by_cases hv : V.Nonempty
  · obtain ⟨p,hp⟩ := hv
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hpos : 0 < s := he ▸ Draw.positive_size (hs p hp).1
    have hh : V ⊆ Draw.fiber m H y s := fun p h => by
      obtain ⟨h,he⟩ := mem_filter.mp h
      exact Draw.mem_fiber.mpr ⟨(hs p h).1,(hs p h).2,he⟩
    have hC := zero_le_one.trans hb.input
    have hq := one_pos.trans_le hb.one
    have hv' := sum_le_sum_of_subset_of_nonneg (f := fun p : Marked => Draw.price p.1)
      hh (fun _ _ _ => price_nonneg _)
    calc
      _ ≤ ∑ p ∈ V, Draw.price p.1 * (t * (C/q)^s) := sum_le_sum fun p hp =>
        (hw p (mem_filter.mp hp).1).trans_eq (by rw [(mem_filter.mp hp).2])
      _ ≤ constant m H ^ s * (t * (C/q)^s) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hv'.trans (Draw.fiber_price ..)) (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm,mul_assoc t (ε/2)]
        exact mul_le_mul_of_nonneg_left (hb.small hpos) ht
  rw [show S.filter (fun p => size p.1 = s) = ∅ from not_nonempty_iff_eq_empty.mp hv,sum_empty]
  positivity

theorem packet_sum (hs : ∀ p ∈ S, Draw.Cluster m H p.2 ∧ y ∈ output m p.2)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t)
    (hw : ∀ p ∈ S, w p ≤ Draw.price p.1 * (t * (C/q)^size p.1)) :
    ∑ p ∈ S, w p ≤ ε*t := by
  let N := S.sup (fun p => size p.1) + 1
  have hm : ∀ p ∈ S, size p.1 ∈ range N :=
    fun p h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun p => size p.1) h))
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (fun s _ => fixed_size hs hb ht hw s)).trans ?_
  rw [← mul_sum]
  have := hb.target
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le N)
    (by positivity : 0 ≤ t*(ε/2))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
