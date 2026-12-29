module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpacetimeShift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Independent shifts along the two null rays put any compact
spacetime window strictly inside the right wedge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Set
open Turn (Event origin)
open Critical.Rotation (EnergyPoint)

def move (a : Event) (s t : ℝ) : Event :=
  (a.1 + s + t,a.2 + WithLp.toLp 2 ![s - t,0])

theorem move_origin (a : Event) (s t : ℝ) (z : EnergyPoint) :
    origin (move a s t) z = origin a z + s * (z.1 + z.2 0) + t * (z.1 - z.2 0) := by
  simp [move,origin,PiLp.add_apply]
  ring

theorem move_inside {f : Event → ℝ} (hc : HasCompactSupport f) (a : Event) :
    ∃ R : ℝ, ∀ s > R, ∀ t < -R, tsupport (fun p => f (p - move a s t)) ⊆ right := by
  let g (p : Event) := |p.1 + a.1| - (p.2 0 + a.2 0)
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨R,hR⟩ := (hc.isCompact.image hg).bddAbove
  refine ⟨R/2,fun s hs t ht => ?_⟩
  rw [Margin.spacetime_translate_support]
  rintro _ ⟨p,hp,rfl⟩
  have hb : |p.1 + a.1| - (p.2 0 + a.2 0) ≤ R := hR ⟨p,hp,rfl⟩
  change |(p + move a s t).1| < (p + move a s t).2 0
  simp only [move,Prod.fst_add,Prod.snd_add,PiLp.add_apply,Matrix.cons_val_zero]
  rw [abs_lt]
  constructor
  · linarith only [hs,hb,neg_le_abs (p.1 + a.1)]
  · linarith only [ht,hb,le_abs_self (p.1 + a.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
end
