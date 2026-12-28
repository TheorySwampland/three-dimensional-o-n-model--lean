module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Wired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Identify
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Shell
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Enlarge the two wired ends separately. Every nonconstant edge now
belongs to the weakened band. This replaces the inhomogeneous graph by
a homogeneous graph at the temperature of the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open StatisticalMechanics PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)
open Endpoint (Vertex root)

variable {K R : ℕ} {b : ℝ}

def enlarge (K R : ℕ) : Vertex K R → Vertex K R
  | none => none
  | some none => some none
  | some (some x) =>
    if x.val ∈ box (2*R) then none
    else if x.val ∈ box ((K-1)*R-1) then some (some x)
    else some none

def collapse (K R : ℕ) (x : Site) : Vertex K R := enlarge K R (root K R x)

private theorem lower {x : Site} {r : ℕ} (hr : 1 ≤ r) (hx : x ∉ box (r-1)) :
    (r : ℝ) ≤ ‖x‖ := by
  have := Residence.radius_gt_of_notMem hx
  exact le_trans (Nat.cast_le.mpr (by omega)) (Residence.radius_le_norm x)

theorem collapse_inner (hK : 4 ≤ K) (hR : 1 ≤ R) {x : Site} (hx : x ∈ box (2*R)) :
    collapse K R x = none := by
  have hlt : ‖x‖ < (K : ℝ) * R := by
    rw [← Nat.cast_mul]
    exact (Critical.mem_box_norm.mp hx).trans_lt (Nat.cast_lt.mpr
      (Nat.mul_lt_mul_of_pos_right (by omega) hR))
  rw [collapse, root]
  split
  · rfl
  · rw [enlarge, ite_eq_left hx]

theorem collapse_outer (hK : 4 ≤ K) (hR : 1 ≤ R) {x : Site}
    (hx : x ∉ box ((K-1)*R-1)) : collapse K R x = some none := by
  have hlt : ((2*R : ℕ) : ℝ) < ‖x‖ :=
    lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_right (by omega : 2 < K-1) hR))
      (lower (Nat.mul_pos (by omega) hR) hx)
  have hne : x ∉ box (2*R) := fun h => hlt.not_ge (Critical.mem_box_norm.mp h)
  have hr : (R : ℝ) < ‖x‖ := lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hlt
  rw [collapse, root, ite_eq_right hr.not_ge]
  split
  · rw [enlarge, ite_eq_right hne, ite_eq_right hx]
  · rfl

theorem collapse_edge (hK : 4 ≤ K) (hR : 1 ≤ R) (e : LatticeBond)
    (he : e ∉ internalBonds (band K R)) :
    collapse K R e.1 = collapse K R (target e) := by
  by_cases hi : e ∈ incidentBonds (box (2*R-1))
  · have hi' := XY.Current.Packing.incident_box (2*R-1) hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*R)] at hi'
    rw [collapse_inner hK hR (mem_internal.mp hi').1,
      collapse_inner hK hR (mem_internal.mp hi').2]
  have hi' := not_or.mp (mt mem_incident.mpr hi)
  have hne : e ∉ internalBonds (box ((K-1)*R)) := by
    intro h
    apply he
    have h₁ := lower (by omega : 1 ≤ 2*R) hi'.1
    have h₂ := lower (by omega : 1 ≤ 2*R) hi'.2
    rw [Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂
    exact mem_internal.mpr ⟨Finset.mem_filter.mpr ⟨(mem_internal.mp h).1, h₁⟩,
      Finset.mem_filter.mpr ⟨(mem_internal.mp h).2, h₂⟩⟩
  have ho : e ∉ incidentBonds (box ((K-1)*R-1)) := by
    intro h
    have h' := XY.Current.Packing.incident_box ((K-1)*R-1) h
    rw [Nat.sub_add_cancel (show 1 ≤ (K-1)*R from Nat.mul_pos (by omega) hR)] at h'
    exact hne h'
  obtain ⟨hx,hy⟩ := not_or.mp (mt mem_incident.mpr ho)
  rw [collapse_outer hK hR hx, collapse_outer hK hR hy]

/-- The homogeneous reading on the enlarged graph, in the original
volume. Its two root angles remain independent integration variables. -/
def homogeneous (K R : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  XY.fourier (fun e : ↥(internalBonds (box (K*R))) =>
    XY.evaluation (collapse K R e.val.1) / XY.evaluation (collapse K R (target e.val)))
    (fun _ => b) ((XY.evaluation (none : Vertex K R) / XY.evaluation (some none)) ^ j)

theorem wired_le_homogeneous (hK : 4 ≤ K) (hR : 1 ≤ R) (hb : 0 ≤ b) (j : ℕ) :
    wired K R b j ≤ homogeneous K R b j := by
  let g := identify (graph (box (K*R)) K R hb) (fun x => root K R x.val)
  rw [wired_eq K R hb]
  refine (fourier_identify g (enlarge K R) none (some none) j).trans_eq ?_
  refine fourier_loops (identify g (enlarge K R)).charge (J := g.coupling)
    (K := fun _ => b) ?_ _
  intro e he
  have hn : e.val ∉ internalBonds (band K R) := by
    intro h
    exact he (ite_eq_left h)
  change XY.evaluation (collapse K R e.val.1) /
    XY.evaluation (collapse K R (target e.val)) = 1
  rw [collapse_edge hK hR _ hn, div_self']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
end
