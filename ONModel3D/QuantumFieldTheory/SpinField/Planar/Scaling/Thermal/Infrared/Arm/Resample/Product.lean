module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Point
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Weight

/-! Separate the observed bonds from the resampled bonds at fixed radial
cap. The exterior sign multiplicity is unchanged by the new coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample

open StatisticalMechanics
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band
open Stress.Fixed.Gap.Arm.Band.Path
open Stress.Fixed.Gap.Arm.Band.Bridge
open Classical

variable {r : Region} {b : Table r} (d : ℝ)

def outerWeight (τ : BondState (D r)) (u : Pattern 2 (D r)) : ℝ :=
  ∏ e : Bond (D r), if seen r e.2.val.1 (target e.2.val) then
    edge (d^2 * strength u e) (flat τ e) else 1

def rates (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))
    (e : Bond (A r)) := d^2 * coupling ρ u v e

def innerWeight (ρ : BondState (A r)) (u : Pattern 2 (D r))
    (v : Pattern 2 (A r)) (b : Table r) : ℝ :=
  ∏ e, edge (rates d ρ u v e) (b e)

theorem outer_nonneg (τ : BondState (D r)) (u : Pattern 2 (D r)) :
    0 ≤ outerWeight d τ u := by
  refine Finset.prod_nonneg fun e _ => ?_
  split
  · exact edge_nonneg (mul_nonneg (sq_nonneg d) (mul_nonneg
      (mul_nonneg NonGaussian.Threshold.betaChi_pos.le (abs_nonneg _)) (abs_nonneg _))) _
  · exact zero_le_one

theorem inner_nonneg (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))
    (b : Table r) : 0 ≤ innerWeight d ρ u v b :=
  Finset.prod_nonneg fun e _ => edge_nonneg (mul_nonneg (sq_nonneg d)
    (coupling_nonneg ρ u v e)) _

theorem inner_zero (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))
    (hb : ¬Central b) : innerWeight d ρ u v b = 0 := by
  unfold Central at hb
  push Not at hb
  obtain ⟨e, he, hb'⟩ := hb
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  have he' : b e = true := by simpa using hb'
  simp [rates, coupling_zero ρ u v e he, edge, he']

variable (τ : BondState (D r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))

private theorem inner_prod (hb : Central b) :
    innerWeight d (restrict τ) u v b =
      ∏ e : Bond (D r), if seen r e.2.val.1 (target e.2.val) then 1 else
        edge (d^2 * strength (refill (interior r) u v) e) (flat (combine τ b) e) := by
  unfold innerWeight
  refine Fintype.prod_of_injective includeEdge (injective_edge r) _ _
    (fun _ he => ite_eq_left (off_range he)) ?_
  intro e
  obtain ⟨hx,hy⟩ := PhaseDiagram.XY.Current.mem_internal.mp e.2.property
  have hh : seen r (includeEdge e).2.val.1 (target (includeEdge e).2.val) ↔
      retain r.s r.L e.2.val.1 (target e.2.val) := seen_iff hx hy
  by_cases he : retain r.s r.L e.2.val.1 (target e.2.val)
  · rw [ite_eq_left (hh.mpr he), rates, coupling_zero _ _ _ _ he, hb e he]
    simp [edge]
  rw [ite_eq_right (mt hh.mp he), strength_interior (restrict τ) u v e he,
    combine_edge τ b e he]
  rfl

theorem product_eq (hb : Central b) :
    Expansion.joint d (refill (interior r) u v) (combine τ b) =
      outerWeight d τ u * innerWeight d (restrict τ) u v b * mult (combine τ b) := by
  unfold Expansion.joint mult
  rw [inner_prod d τ u v hb, outerWeight, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : seen r e.2.val.1 (target e.2.val)
  · rw [ite_eq_left he, ite_eq_left he, mul_one, strength_fixed u v he,
      combine_on_seen τ b e he]
  rw [ite_eq_right he, ite_eq_right he, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Resample
end
