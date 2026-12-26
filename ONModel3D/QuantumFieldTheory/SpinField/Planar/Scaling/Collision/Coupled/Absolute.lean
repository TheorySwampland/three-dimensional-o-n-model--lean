module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Absolute.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Ordered
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Total

/-! On a fine mesh the shape is nonnegative throughout each sample.
The layer supports are disjoint, so absolute value also commutes with
their total. Changing the sign of individual layers preserves the
product of their separate vacuum factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter Replica
open Collision.Ring (Stack)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ}
    {Γ : Ring.Gauge} {A : Band} {S : Stack}

theorem FitsAt.absolute_field {Q : BudgetAt ν z Γ} (h : FitsAt Q A S) :
    ∀ᶠ n : ℕ in Γ.net, S.absolute.field z n = |S.field z n| ∧
      Layer.total (S.absolute.field z n) Finset.univ = |Layer.total (S.field z n) Finset.univ| ∧
      Layer.vacuum ν (S.absolute.field z n) Finset.univ =
        Layer.vacuum ν (S.field z n) Finset.univ := by
  have hp := h.strong.toPlanAt
  have he : ∀ᶠ n : ℕ in atTop, ∀ j : Fin S.length, S.absolute.field z n j = |S.field z n| j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [(S.zone j).in_region (hp.profile j).width] with n hn
    exact ((S.zone j).abs_dose z (S.dose j)
      (fun i hi => ((hp.profile j).shape _ (hn i hi)).1)).symm
  filter_upwards [he.filter_mono Γ.late, hp.ordered Q.control Q.capacity] with n hn ho
  have hf : S.absolute.field z n = |S.field z n| := funext hn
  rw [hf]
  exact ⟨rfl, (Layer.total_abs _ _ ho.1.disjoint).symm, Layer.vacuum_abs Q.control.free ho.2 _⟩

theorem Fits.absolute_field (h : Fits Q A S) :
    ∀ᶠ n : ℕ in atTop, S.absolute.field z n = |S.field z n| ∧
      Layer.total (S.absolute.field z n) Finset.univ = |Layer.total (S.field z n) Finset.univ| ∧
      Layer.vacuum ν (S.absolute.field z n) Finset.univ =
        Layer.vacuum ν (S.field z n) Finset.univ :=
  h.general.absolute_field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
