module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Room

/-! The original expense record pays for the translated axial points even when the insertion offset exceeds their separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

open Critical Network Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (shell thickness Index extentBox)
open scoped Classical

variable {κ A : Type} [Fintype A] {m g j C D : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {v : Site} {F : Flow.Frame κ}

theorem record_room (h : Expense.Record K g j p) (hC : 2 ≤ C)
    (hm : F.period = (width m:ℝ)) (hD : D ≤ j) :
    Survey.sites K (shell m g (thickness 4 j)) p ⊆ Layout.domain m (C*j) ∧
    ∀ i : Index p, D ≤ (p.get i).2.1 ∧
      ∀ v : Site, ‖(p.get i).1+v‖ ≤ F.period^(C*j) →
        Lag.Puncture.Axial.Room (Layout.size m (C*j)) j (p.get i).1 (p.get i).2.1 v := by
  have hj := h.large
  have hb := h.base
  have hC₀ := Nat.mul_le_mul_right j hC
  have hs : Layout.size m j ≤ width m^(C*j) := by
    have hh := (Nat.lt_two_pow_self (n := j)).le.trans (Nat.pow_le_pow_left hb j)
    rw [Layout.size]
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (width_pos m) (by omega)
  have hR : extentBox m j + 4*(width m*width m^j) ≤ Layout.size m j := by
    simpa only [one_mul] using Lag.Puncture.Merge.capacity h (le_refl 1)
  refine ⟨Lag.Puncture.Merge.covered h (by omega),?_⟩
  intro i
  have hd := (Lag.Puncture.Merge.smaller h i).le
  refine ⟨(hD.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans hd,?_⟩
  intro v hv
  have ha := h.upper i
  have hz : ‖(p.get i).1‖ ≤ (extentBox m j:ℝ) :=
    mem_box_norm.mp (h.parcel.inside (Survey.included K _ p i (by simp [Survey.support])))
  have hl : ((p.get i).2.1:ℝ) ≤ F.period^(C*j) := by
    rw [hm,← Nat.cast_pow]
    exact Nat.cast_le.mpr (by omega)
  refine room F hm (by omega) ?_ hv hl ((Nat.cast_le.mpr hd).trans hl)
  rw [hm,← Nat.cast_pow]
  exact hz.trans (Nat.cast_le.mpr (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
