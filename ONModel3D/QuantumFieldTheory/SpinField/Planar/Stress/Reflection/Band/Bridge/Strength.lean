module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Interior

/-! Resampling the central spins leaves the fixed bonds unchanged and gives the contracted rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region}

def coupling (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r)) :
    Bond (A r) → ℝ :=
  (inner ρ).rates (rate (model ρ u)) (angle (S r) (T r) v)

theorem coupling_nonneg (ρ : BondState (A r)) (u : Pattern 2 (D r))
    (v : Pattern 2 (A r)) : 0 ≤ coupling ρ u v :=
  (inner ρ).rates_nonneg (rate_nonneg _) (fun _ => (angle_mem _ _ _ _).1)

variable (ρ : BondState (A r)) (u : Pattern 2 (D r)) (v : Pattern 2 (A r))

theorem refill_fixed {x : ↥(D r)} (hx : x.val ∉ interior r) :
    refill (interior r) u v x = u x := by
  by_cases h : x.val ∈ A r <;> simp [refill, hx, h]

theorem strength_fixed {e : Bond (D r)} (he : seen r e.2.val.1 (target e.2.val)) :
    strength (refill (interior r) u v) e = strength u e := by
  have hx : (Angle.start (D r) e.2).val ∉ interior r :=
    seen_outside (norm_step e.2.val) he
  have hy : (Angle.stop (D r) e.2).val ∉ interior r :=
    seen_outside (show dist (target e.2.val) e.2.val.1 ≤ 1 by rw [dist_comm]; exact norm_step _)
      (seen_comm.mp he)
  unfold strength
  rw [refill_fixed u v hx, refill_fixed u v hy]

theorem project_abs (i : Fin 2) (x : ↥(A r)) :
    |(refill (interior r) u v (includeSite x)).val i| =
      coeff u i x * angle (S r) (T r) v (node ρ i x) := by
  by_cases h : x.val ∈ S r ∪ T r
  · have hn : (includeSite x).val ∉ interior r :=
      fun hi => (Finset.mem_sdiff.mp hi).2 h
    have ho : (owner ρ i x).val ∈ S r ∪ T r :=
      Finset.mem_union.mpr ((Finset.mem_union.mp h).imp owner_first owner_last)
    rw [refill_fixed u v hn]
    simp [node, angle, coeff, h, ho]
  have hi : x.val ∈ interior r := Finset.mem_sdiff.mpr ⟨x.property,h⟩
  have he : refill (interior r) u v (includeSite x) = v x := by
    unfold refill
    rw [dite_eq_left (show (includeSite x).val ∈ A r from x.property),
      ite_eq_left (show (includeSite x).val ∈ interior r from hi)]
    exact congrArg v (Subtype.ext rfl)
  rw [he]
  simp [node, angle, coeff, h, owner_middle]

theorem coupling_zero (e : Bond (A r)) (he : retain r.s r.L e.2.val.1 (target e.2.val)) :
    coupling ρ u v e = 0 := by
  obtain ⟨hx,hy⟩ := mem_internal.mp e.2.property
  have h := retained_sides hx hy he
  have hx' : (Angle.start (A r) e.2).val ∈ S r ∪ T r :=
    Finset.mem_union.mpr (h.imp And.left And.left)
  have hy' : (Angle.stop (A r) e.2).val ∈ S r ∪ T r :=
    Finset.mem_union.mpr (h.imp And.right And.right)
  simp [coupling, Network.rates, rate, Model.base, hx', hy']

theorem strength_interior (e : Bond (A r)) (he : ¬retain r.s r.L e.2.val.1 (target e.2.val)) :
    strength (refill (interior r) u v) (includeEdge e) = coupling ρ u v e := by
  have hn : ¬((Angle.start (A r) e.2).val ∈ S r ∪ T r ∧
      (Angle.stop (A r) e.2).val ∈ S r ∪ T r) :=
    fun h => he (retained_of_ends h.1 h.2 (norm_step _))
  unfold strength
  rw [include_start, include_stop, project_abs ρ, project_abs ρ]
  simp only [coupling, Network.rates, rate, Model.base, ite_eq_right hn, inner,
    model, includeEdge]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
