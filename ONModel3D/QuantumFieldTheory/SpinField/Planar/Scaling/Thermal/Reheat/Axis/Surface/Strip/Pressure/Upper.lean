module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! The critical wall response controls a block increment at every lower temperature in the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open Length (Band)
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_subset)
open Planar.Recovery.Plane.Pressure (tip place chart slot support retained patch center
  tip_slot chart_injective)

variable (β : Band) {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
open Planar.Recovery.Plane.Pressure (outside cut_ends outside_chart wall_disjoint
  neighbor attach wall_uniform)
open Stress.Fixed.Construction (cubeWall)

def exterior (p : Site →+ T) (c : T) (n : ℕ) (A : Finset T) :=
  graphWeight Prod.fst (tip p) (outerBond β p c (box n) A)

theorem exterior_depends (p : Site →+ T) {n : ℕ} (c : T) (hn : 0 < n) (A : Finset T)
    (z w : T → Circle) (h : ∀ i ∈ outside p c n, z i = w i) :
    exterior β p c n A z = exterior β p c n A w := by
  unfold exterior graphWeight
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ support p c (box n)
  · simp only [outerBond,ite_eq_left he,zero_mul]
  obtain ⟨hf,ht⟩ := cut_ends p c hn he
  rw [h _ hf,h _ ht]

variable {p : Site →+ T} {n r : ℕ} {C : ℝ}

theorem split (c : T) (o : ↥(box n)) (hp : Set.InjOn p (↑(box n) : Set Site)) (A : Finset T) :
    (∫ z, exterior β p c n A z *
      Tube.weight (β : ℝ) o (retained p c (box n) A) (z ∘ chart p c (box n))
      ∂XY.product T) = partition β p A := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← inner_weight β c o hp A z, exterior, graphWeight, graphWeight, graphWeight,
    ← Real.exp_add, ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_mul]
  by_cases h : e ∈ support p c (box n) <;> simp [innerBond,outerBond,h]

omit [Fintype T] in
private theorem local_marginal (c : T) (A : Finset T) (hr : 1 ≤ r)
    (hp : Set.InjOn p (↑(box (4*r)) : Set Site))
    (h : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C)
    (z : ↥(box (4*r)) → Circle) :
    let m := fun B => marginal (region (box (4*r)) (cubeWall (4*r)))
      (Tube.weight (β : ℝ) (center r) (retained p c (box (4*r)) B)) z
    m (A ∪ patch p c r) ≤ Real.exp (2*C^2) * m A := by

  intro m
  let _ : Detect.Coupling β := ⟨(Length.in_band β.property).1, β.property.2⟩
  refine Detect.Tube.marginal_upper_lattice (center r) ?_ (Finset.filter_subset _ _) ?_
    (wall_disjoint hr) h z
  · intro e he
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hb,Finset.mem_union_left _ ha⟩
  intro e he
  obtain ⟨hn,hm⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hn
  have hh := (Finset.mem_union.mp ha).resolve_left
    (fun ho => hm (Finset.mem_filter.mpr ⟨hb,ho⟩))
  obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hh
  have hq : x = e.1 :=
    hp (Angle.box_le_box (by omega : r ≤ 4*r) hx) (mem_internal.mp hb).1 (add_left_cancel hxe)
  rw [hq] at hx
  exact ⟨Angle.box_le_box (by omega : r ≤ r+1) hx, (neighbor hx e.2).1⟩

theorem ratio (c : T) (A : Finset T) (hr : 1 ≤ r)
    (hp : Set.InjOn p (↑(box (4*r)) : Set Site))
    (h : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    let unit := fun B => total β (center r) (retained p c (box (4*r)) B)
    let B := A ∪ patch p c r
    partition β p B / unit B ≤ Real.exp (2*C^2) * (partition β p A / unit A) := by
  let B := A ∪ patch p c r
  let M (D : Finset T) := Tube.weight (β : ℝ) (center r) (retained p c (box (4*r)) D)
  let F := exterior β p c (4*r) A
  have hM (D) : Continuous (M D) := continuous_graphWeight _ _ _
  have hF : Continuous F := continuous_graphWeight _ _ _
  have hx : F = exterior β p c (4*r) B := by
    unfold F exterior B
    rw [outer_eq β p c r A hr]
  have ha := attach (chart_injective c hp) (outside_chart c hp) (hM B) (hM A)
    hF (fun _ => (Real.exp_pos _).le) (exterior_depends β p c (by omega : 0 < 4*r) A)
    (local_marginal β c A hr hp h)
  have hb : (∫ z, F z * M B (z ∘ chart p c (box (4*r))) ∂XY.product T) = partition β p B := by
    rw [hx]
    exact split β c (center r) hp B
  rw [hb] at ha
  unfold F M at ha
  rw [split β c (center r) hp A] at ha
  exact ha

theorem upper (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r)
    (hp : Set.InjOn p (↑(box (5*r)) : Set Site)) {C : ℝ}
    (h : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    value β p (A ∪ patch p c r) - value β p A ≤ change β p c r A + 2*C^2 := by
  let B := A ∪ patch p c r
  have hsub : Set.InjOn p (↑(box (4*r)) : Set Site) :=
    hp.mono (show box (4*r) ⊆ box (5*r) from Angle.box_le_box (by omega))
  let E := fun D => retained p c (box (4*r)) D
  have he (D) := total_pos β (center r) (E D)
  have hp' (D) := partition_pos β p D
  have hi := Real.log_le_log (div_pos (hp' B) (he B)) (ratio β c A hr hsub h)
  rw [Real.log_div (hp' B).ne' (he B).ne',
    Real.log_mul (Real.exp_pos _).ne' (div_pos (hp' A) (he A)).ne',
    Real.log_exp,Real.log_div (hp' A).ne' (he A).ne'] at hi
  change value β p B - price β p c r B ≤ 2*C^2 + (value β p A - price β p c r A) at hi
  unfold change
  dsimp only [B] at hi
  linarith only [hi]

theorem comparisons : ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Band, Comparisons β K := by
  obtain ⟨C,hC⟩ := wall_uniform Current.bounded_twist
  refine ⟨2*C^2, mul_nonneg zero_le_two (sq_nonneg _), ?_⟩
  intro β B _ _ _ p c r A hr hp
  exact ⟨lower β p c r A hr hp, upper β p c r A hr hp (hC r hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure
end
