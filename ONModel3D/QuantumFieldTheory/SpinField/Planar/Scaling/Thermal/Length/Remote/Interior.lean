module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Clock

/-! Short legs for the common stopping estimate. The first site
may be on the outer face of the sampling window, so the second
site is allowed to extend into the intact collar. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (place place_eq cube)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open Current.Twist.Row.Jump (interior)

variable {I : Type} [Fintype I] {β : ℝ} {N s B : ℕ} {q : I → ℝ} {w : Site}

theorem short (hb : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (π : ↥(box N) → I) (hq : Linear.Clear (q ∘ π) w (4*s)) :
    interior (Ring.identify (freeGraph hb.1.le (box N)) π) (π ∘ place N w) q β B s := by
  intro i hi v hv
  have hd : ‖i‖ + (s:ℝ) ≤ ↑(4*s:ℕ) :=
    (add_le_add (mem_box_norm.mp hi) le_rfl).trans
      (by exact_mod_cast (show 3*s+s ≤ 4*s by omega))
  have hh : i+v ∈ box (4*s) := mem_box_norm.mpr ((norm_add_le _ _).trans
    ((add_le_add le_rfl ((mem_box_norm.mp hv).trans
      (Nat.cast_le.mpr (Nat.div_le_self s B)))).trans hd))
  have hi' := place_eq hq.room i (Cut.box_subset (show 3*s ≤ 4*s by omega) hi)
  have hv' := place_eq hq.room _ hh
  have hx : cube (w+i) (3*(s/B)) (place N w i) := by
    rw [cube,hi',sub_self]
    simp [mem_box_norm]
  have hy : cube (w+i) (3*(s/B)) (place N w (i+v)) := by
    rw [cube,hv',← add_assoc,add_sub_cancel_left]
    exact Cut.box_subset (show s/B ≤ 3*(s/B) by omega) hv
  have ht := (Nat.mul_le_mul_right (s/B) hB).trans (Nat.mul_div_le s B)
  have hu := Interior.residual hb (hq.shift hd) _ _ hx hy ht
  rw [hi',hv',← add_assoc,add_sub_cancel_left] at hu
  exact hu.trans (add_le_add (Weak.Lower.contracted _ π q _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
