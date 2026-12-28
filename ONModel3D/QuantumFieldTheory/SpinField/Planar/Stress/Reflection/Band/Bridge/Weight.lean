module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Count

/-! Factor the bond weights into the saved contribution and the resampled center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

open Classical

variable {r : Region} {b : Bond (A r) → Bool}

def savedWeight (τ : BondState (D r)) (u : Pattern 2 (D r)) : ℝ :=
  ∏ e : Bond (D r), if seen r e.2.val.1 (target e.2.val) then
    edge (strength u e) (flat τ e) else 1

def center (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))
    (b : Bond (A r) → Bool) : ℝ :=
  ∏ e : Bond (A r), edge (coupling ρ u v e) (b e)

theorem savedWeight_nonneg (τ : BondState (D r)) (u : Pattern 2 (D r)) :
    0 ≤ savedWeight τ u := by
  refine Finset.prod_nonneg fun e _ => ?_
  split
  · exact edge_nonneg (mul_nonneg (mul_nonneg Threshold.betaChi_pos.le
      (abs_nonneg _)) (abs_nonneg _)) _
  · exact zero_le_one

theorem center_nonneg (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))
    (b : Bond (A r) → Bool) : 0 ≤ center ρ u v b :=
  Finset.prod_nonneg fun e _ => edge_nonneg (coupling_nonneg ρ u v e) _

theorem center_zero (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))
    (hb : ¬Central b) : center ρ u v b = 0 := by
  unfold Central at hb
  push Not at hb
  obtain ⟨e, he, hb'⟩ := hb
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  have he' : b e = true := by simpa using hb'
  simp [coupling_zero ρ u v e he, edge, he']

variable (τ : BondState (D r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))

private theorem off_range {e : Bond (D r)} (he : e ∉ Set.range (@includeEdge r)) :
    seen r e.2.val.1 (target e.2.val) := by
  by_contra h
  have hm : e.2.val ∈ internalBonds (A r) := mem_internal.mpr
    ⟨Classical.byContradiction fun hn => h (.inr (.inl hn)),
     Classical.byContradiction fun hn => h (.inr (.inr hn))⟩
  exact he ⟨(e.1, ⟨e.2.val,hm⟩), rfl⟩

private theorem center_prod (hb : Central b) :
    center (restrict τ) u v b =
      ∏ e : Bond (D r), if seen r e.2.val.1 (target e.2.val) then 1 else
        edge (strength (refill (interior r) u v) e) (flat (combine τ b) e) := by
  unfold center
  refine Fintype.prod_of_injective includeEdge (injective_edge r) _ _
    (fun _ he => ite_eq_left (off_range he)) ?_
  intro e
  obtain ⟨hx,hy⟩ := mem_internal.mp e.2.property
  have hh : seen r (includeEdge e).2.val.1 (target (includeEdge e).2.val) ↔
      retain r.s r.L e.2.val.1 (target e.2.val) := seen_iff hx hy

  by_cases he : retain r.s r.L e.2.val.1 (target e.2.val)
  · rw [ite_eq_left (hh.mpr he), coupling_zero _ _ _ _ he, hb e he]
    simp [edge]
  rw [ite_eq_right (mt hh.mp he), strength_interior (restrict τ) u v e he,
    combine_edge τ b e he]

theorem product_eq (hb : Central b) :
    jointWeight (refill (interior r) u v) (combine τ b) =
      savedWeight τ u * center (restrict τ) u v b * mult (combine τ b) := by
  unfold jointWeight mult
  rw [center_prod τ u v hb, savedWeight, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : seen r e.2.val.1 (target e.2.val)
  · rw [ite_eq_left he, ite_eq_left he, mul_one, strength_fixed u v he,
      combine_on_seen τ b e he]
  rw [ite_eq_right he, ite_eq_right he, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
