module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
import Mathlib.Tactic.Ring

/-! Probe the local measure of the first period by the exterior
words of the second period, with all the original coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Slot (Room Placement Mass pairing pairing_analytic pairing_point)
open Table (Map)
open scoped Classical

variable {κ κ' : Type} [Fintype κ'] {F : Frame κ} (H : Frame κ')
    {q γ : ℝ} {u : Wide} (h : Room F q u γ) (o : F.Tables)

def exterior (x : Map F.Tone) : Mass F q →L[ℝ] κ' → ℝ :=
  ∑ j, (pairing h.fit.one h.upper u (H.topWord j Frame.unit.2) o x).smulRight
    (fun i => H.ends.left i j)

omit [Fintype κ'] in
theorem exterior_apply (x : Map F.Tone) (y : Mass F q) (i : κ') :
    exterior H h o x y i = ∑ j, pairing h.fit.one h.upper u (H.topWord j Frame.unit.2) o x y *
      H.ends.left i j := by
  rw [exterior,_root_.sum_apply,Finset.sum_apply]
  rfl

theorem exterior_analytic (x : Map F.Tone) :
    AnalyticAt ℝ (exterior H h o) x := by
  unfold exterior
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact ((StrongDual.smulRightL ℝ (Mass F q) (κ' → ℝ)).analyticAt_bilinear _).comp
    ((pairing_analytic h.fit.one h.upper u (H.topWord j Frame.unit.2) o x).prod
      (analyticAt_const (v := fun i => H.ends.left i j)))

variable [Fintype κ] (p : Placement F q)

omit [Fintype κ'] in
theorem exterior_advance (x : Map F.Tone) (n : ℕ) (i : κ') (k : κ) :
    exterior H h o x (h.advance n (p.column u (Pi.single k 1))) i =
      γ^(n+1) * ∑ j, ∑ l, H.ends.left i j * F.ends.right k l *
        value F.cost F.period_pos (F.put o u.width x) u.width
          (join (H.topWord j Frame.unit.2) (Slot.arm F n (F.lowWord l))) := by
  rw [exterior_apply,p.column_single,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,h.advance_point,map_smul,map_smul,smul_eq_mul,smul_eq_mul,pairing_point]
  simp only [Slot.armLabel]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
