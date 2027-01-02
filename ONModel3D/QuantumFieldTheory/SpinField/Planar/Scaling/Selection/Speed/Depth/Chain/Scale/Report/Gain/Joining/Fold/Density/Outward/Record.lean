module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Diameter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The square-root room of the original marked survey pays for any fixed enlargement of the annulus depth. Both displaced reference centers satisfy the same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Filter Finset Reference TreeJet
open Survey (thickness axis Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m c j g : ℕ} {A : Type} [Fintype A] {K : Channel (width m) A}
    {w : List Signal.Mark}

theorem enough (hm : 1 < width m) (c : ℕ) :
    ∀ᶠ j in atTop, 16*width m*(2*c)^4 ≤ Nat.sqrt (Contact.sizeBox m * width m^j) := by
  let a := 16*width m*(2*c)^4
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hm).eventually_ge_atTop (a*a)] with j hj
  exact Nat.le_sqrt.mpr (hj.trans (Nat.le_mul_of_pos_left _ (by unfold Contact.sizeBox; omega)))

theorem enlarged (h : Expense.Record K g j w)
    (hl : 16*width m*(2*c)^4 ≤ Nat.sqrt (Contact.sizeBox m * width m^j))
    (hc : 1 ≤ c) (i : Index w) :
    16*(width m*(32*thickness 4 (2*c*j))) ≤ (w.get i).2.1 := by
  have hx := (h.position i).fits.2.1
  rw [pow_one] at hx
  have he := hl.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hx)
  have hj := (h.fits i).positive
  have ht : thickness 4 (2*c*j) = (2*c)^4 * thickness 4 j := by
    rw [thickness,thickness,max_eq_right hj,
      max_eq_right (Nat.mul_pos (by omega : 0 < 2*c) hj),mul_pow]
  rw [ht]
  refine le_trans (le_of_eq ?_)
    ((Nat.mul_le_mul_right (32*thickness 4 j) he).trans
      ((h.room i).bounds.1.trans (by have := h.small i; omega)))
  ring

theorem place (h : Expense.Record K g j w)
    (hl : 16*width m*(2*c)^4 ≤ Nat.sqrt (Contact.sizeBox m * width m^j))
    (hc : 1 ≤ c) (i : Index w) (p : Site)
    (hp : ‖p‖ ≤ (TreeJet.Layout.smallBox m j:ℝ) + (w.get i).2.1) :
    Place m c j (w.get i).2.1 p := by
  refine ⟨hc,h.base,h.large,enlarged h hl hc i,h.upper i,hp.trans ?_⟩
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine (Nat.add_le_add_left (h.upper i) _).trans ?_
  rw [TreeJet.Layout.smallBox,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem either (h : Expense.Record K g j w)
    (hl : 16*width m*(2*c)^4 ≤ Nat.sqrt (Contact.sizeBox m * width m^j))
    (hc : 1 ≤ c) (i : Index w) :
    let a := w.get i
    Place m c j a.2.1 (a.1+axis a.2.1) ∧ Place m c j a.2.1 (a.1-axis a.2.1) ∧
    Place m c j a.2.1 0 ∧ Place m c j a.2.1 (axis a.2.1) := by
  have hu := (h.position i).center_le
  have hv := Magnet.norm_axis (w.get i).2.1
  refine ⟨place h hl hc i _ ((norm_add_le ..).trans (add_le_add hu hv.le)),
    place h hl hc i _ ((norm_sub_le ..).trans (add_le_add hu hv.le)),
    place h hl hc i _ ?_,place h hl hc i _ ?_⟩
  · rw [norm_zero]; positivity
  exact hv.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
