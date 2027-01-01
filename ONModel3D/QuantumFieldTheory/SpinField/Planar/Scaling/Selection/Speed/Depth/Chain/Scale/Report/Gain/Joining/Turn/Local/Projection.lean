module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Clip

/-! A view sees exactly the projected support, including the empty and singleton cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Network Network.Flow Acceleration Acceleration.Bundle
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r : ℝ}

theorem view_clip (A : ℝ) (U X : Finset Site) (x : Activity F u r) :
    view F u r A X (clip F u r U x) = if X ⊆ U then view F u r A X x else 0 := by
  by_cases h : 2 ≤ X.card
  · rw [view,dite_eq_left h,higher_apply,higher_apply]
    have he := keep_apply (fun Y : SupportIndex => Y.val ⊆ U) x.2 ⟨X,h⟩
    by_cases hh : X ⊆ U
    · rw [ite_eq_left hh] at he ⊢
      exact congrArg ((Bundle.weight A X)⁻¹ • ·) he
    rw [ite_eq_right hh] at he ⊢
    exact (congrArg ((Bundle.weight A X)⁻¹ • ·) he).trans (smul_zero _)
  by_cases hh : X.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hh
    have he := keep_apply (· ∈ U) x.1 i
    rw [view_singleton,singleton_apply,singleton_apply]
    by_cases hi : i ∈ U
    · rw [ite_eq_left hi] at he
      rw [ite_eq_left (Finset.singleton_subset_iff.mpr hi)]
      exact congrArg (Start.move F u r i) (congrArg (Support.toSingle r) he)
    rw [ite_eq_right hi] at he
    rw [ite_eq_right (fun ha => hi (Finset.singleton_subset_iff.mp ha))]
    exact (congrArg (Start.move F u r i) (congrArg (Support.toSingle r) he)).trans
      (by rw [map_zero,map_zero])
  rw [view,dite_eq_right h,dite_eq_right hh]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
