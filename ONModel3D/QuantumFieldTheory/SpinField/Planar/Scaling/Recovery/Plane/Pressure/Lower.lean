module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Increase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Lower.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist (graphWeight continuous_graphWeight)
open Stress.Fixed.Construction.WallGate
open Critical (mem_box_norm)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- The pressure contribution of the chart's inner couplings is its free
lattice partition function. -/
theorem inner_total {p : Site →+ T} {Ω : Finset Site} (c : T) (o : ↥Ω)
    (hp : Set.InjOn p (Ω : Set Site)) (A : Finset T) :
    (∫ z, graphWeight Prod.fst (tip p) (innerBond p c Ω A) z ∂XY.product T) =
      total o (retained p c Ω A) := by
  calc
    _ = ∫ z, Tube.weight betaChi o (retained p c Ω A) (z ∘ chart p c Ω) ∂XY.product T :=
      integral_congr_ae (Eventually.of_forall (inner_weight c o hp A))
    _ = _ := restrict_integral (chart_injective c hp) (continuous_graphWeight _ _ _)

omit [Fintype T] in
private theorem inner_add (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r) :
    innerBond p c (box (4*r)) A + (bond (A ∪ patch p c r) - bond A) =
      innerBond p c (box (4*r)) (A ∪ patch p c r) := by
  funext e
  simp only [Pi.add_apply,Pi.sub_apply]
  by_cases hs : e ∈ support p c (box (4*r))
  · simp only [innerBond,ite_eq_left hs]
    ring
  have he : bond (A ∪ patch p c r) e = bond A e := by
    simpa only [outerBond,ite_eq_right hs] using congrFun (outer_eq p c r A hr) e
  simp only [innerBond,ite_eq_right hs,he,sub_self,add_zero]

/-- Filling the patch increases the periodic pressure by at least the free
pressure increment in its encompassing chart. -/
theorem lower (p : Site →+ T) (c : T) (r : ℕ) (A : Finset T) (hr : 1 ≤ r)
    (h : Set.InjOn p (↑(box (5*r)) : Set Site)) :
    change p c r A ≤ value p (A ∪ patch p c r) - value p A := by
  let Ω := box (4*r)
  let B := A ∪ patch p c r
  let J := bond A
  let L := innerBond p c Ω A
  let M := bond B - J
  have hp : Set.InjOn p (Ω : Set Site) := h.mono (by
    intro x hx
    exact mem_box_norm.mpr ((mem_box_norm.mp hx).trans
      (by exact_mod_cast (Nat.mul_le_mul_right r (by decide : 4 ≤ 5)))))
  have hzero (D : Finset T) (e : T × Fin 3) : 0 ≤ bond D e :=
    ite_nonneg betaChi_pos.le le_rfl
  have hL : 0 ≤ L := fun e => ite_nonneg (hzero A e) le_rfl
  have hM : 0 ≤ M := by
    intro e
    change 0 ≤ bond B e - bond A e
    apply sub_nonneg.mpr
    by_cases he : e.1 ∈ A
    · have hh : e.1 ∈ B := Finset.mem_union_left _ he
      simp only [bond,ite_eq_left he,ite_eq_left hh,le_refl]
    simpa only [bond,ite_eq_right he] using hzero B e
  have hJ : L ≤ J := by
    intro e
    change innerBond p c Ω A e ≤ bond A e
    unfold innerBond
    split
    · exact le_rfl
    · exact hzero A e
  have hLadd : L + M = innerBond p c Ω B := inner_add p c r A hr
  have hJadd : J + M = bond B := by
    funext e
    change J e + (bond B e - J e) = bond B e
    ring
  have hi := increase Prod.fst (tip p) hL hM hJ
  rw [hLadd,hJadd,inner_total c (center r) hp B,inner_total c (center r) hp A] at hi
  change total (center r) (retained p c Ω B) * partition p A ≤
    partition p B * total (center r) (retained p c Ω A) at hi
  have hB := total_pos (center r) (retained p c Ω B)
  have hA := total_pos (center r) (retained p c Ω A)
  have hl := Real.log_le_log (mul_pos hB (partition_pos p A)) hi
  rw [Real.log_mul hB.ne' (partition_pos p A).ne',Real.log_mul (partition_pos p B).ne' hA.ne'] at hl
  unfold change price value
  change Real.log (total (center r) (retained p c Ω B)) -
      Real.log (total (center r) (retained p c Ω A)) ≤
    Real.log (partition p B) - Real.log (partition p A)
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
