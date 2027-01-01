module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Expense
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When a chain is split, the new unit and every cap remain powers of the original period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

theorem power_ratio (F : Frame κ) (n : ℕ) :
    ∃ p : ℤ, F.ratio.val^n = F.period^p :=
  ⟨((F.long*n:ℕ):ℤ),by rw [zpow_natCast,pow_mul]; rfl⟩

theorem power_first (hw : F.Tuned w) (i : Fin w.1) :
    ∃ p : ℤ, (w.2 i).first = F.period^p := ⟨_,(hw i).symm⟩

theorem tuned_fragment (hw : F.Tuned w) (hv : ∀ i, ∃ j,
    Fragment F.protect F.ratio.val (v.2 i) (w.2 j)) : F.Tuned v := by
  intro i
  obtain ⟨j,h⟩ := hv i
  obtain ⟨n,hn⟩ := h.unit
  obtain ⟨p,hp⟩ := power_mul (power_first hw j) (power_ratio F n)
  exact Slot.tuned_of_power F (hn.trans hp)

theorem tuned_pattern (hp : Slot.Placement F (1/3)) (hs : ∃ p : ℤ, s.2.val = F.period^p)
    (t : Pattern) : F.Tuned (t.at F.ends.unit s) := by
  obtain ⟨p,he⟩ := power_mul hp.lattice hs
  exact fun _ => Slot.tuned_of_power F he

namespace Cut

variable (h : Cut F.protect F.ratio.val w s n z) (hw : F.Tuned w)

include h hw

theorem power : ∃ p : ℤ, s.2.val = F.period^p := by
  obtain ⟨t,l,he,_,hs⟩ := h.mark
  have ht := power_first hw z
  rw [he] at ht
  rw [hs]
  exact power_mul ht (power_ratio F n)

theorem tuned_inner : F.Tuned (innerPart F.ratio.val s w) := by
  refine tuned_fragment hw fun i => ?_
  obtain ⟨j,_,_,hij,_⟩ := h.left i
  exact ⟨j,hij⟩

theorem tuned_outer : F.Tuned (outerPart F.ratio.val F.ratio.property s w) := by
  refine tuned_fragment hw fun i => ?_
  obtain ⟨j,_,_,hij,_⟩ := h.right i
  exact ⟨j,hij⟩

theorem proper_drop : Proper F (unmark F.ratio.val F.ratio.property s w) :=
  ⟨h.unmark_legal,Slot.tuned_join F (h.tuned_inner hw) (h.tuned_outer hw)⟩

theorem proper_left (hf : Fit F) (hp : Slot.Placement F (1/3)) (i : Fin F.ends.count) :
    Proper F (join (innerPart F.ratio.val s w) ((F.ends.outer i).at F.ends.unit s)) :=
  ⟨h.cap_left hf i,Slot.tuned_join F (h.tuned_inner hw) (tuned_pattern hp (h.power hw) _)⟩

theorem proper_right (hf : Fit F) (hp : Slot.Placement F (1/3)) (i : Fin F.ends.count) :
    Proper F (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner i).at F.ends.unit s)) :=
  ⟨h.cap_right hf i,Slot.tuned_join F (h.tuned_outer hw) (tuned_pattern hp (h.power hw) _)⟩

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
