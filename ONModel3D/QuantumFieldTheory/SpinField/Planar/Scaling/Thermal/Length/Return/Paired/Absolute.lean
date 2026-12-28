module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Absolute.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Total

/-! Taking the absolute dose preserves the plan on every mesh.
The separate vacuum factors use the sign symmetry of the same
underlying active state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter
open Collision.Ring (Stack)
open Collision.Coupled (useStack)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {A : Evolution.Band} {S : Stack}

theorem FitsAt.absolute (h : FitsAt Q A S) :
    FitsAt Q A S.absolute := by
  have hp := h.strong
  refine ⟨⟨⟨hp.profile, hp.apart, hp.order, ?_, ?_, hp.leak, hp.tiny⟩,
    ?_, hp.tiny_pair⟩, h.safe⟩
  · simpa only [Stack.absolute, Ring.cost, abs_abs] using hp.small
  · exact (S.absolute_total Q.M).trans_le hp.bound
  · simpa only [Stack.absolute, Ring.cost, abs_abs] using hp.small_pair

theorem FitsAt.use_fits_at (h : FitsAt Q A S) (p : Bool) :
    FitsAt Q A (useStack p S) := by
  cases p
  · exact h
  · exact h.absolute

theorem FitsAt.absolute_field (h : FitsAt Q A S) :
    ∀ᶠ n : ℕ in Γ.net, S.absolute.field z n = |S.field z n| ∧
      Replica.Layer.total (S.absolute.field z n) Finset.univ = |Replica.Layer.total (S.field z n) Finset.univ| ∧
      Replica.Layer.vacuum (ν n) (S.absolute.field z n) Finset.univ =
        Replica.Layer.vacuum (ν n) (S.field z n) Finset.univ := by
  have hp := h.strong.toPlanAt
  have he : ∀ᶠ n : ℕ in atTop, ∀ j : Fin S.length, S.absolute.field z n j = |S.field z n| j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [(S.zone j).in_region (hp.profile j).width] with n hn
    exact ((S.zone j).abs_dose z (S.dose j)
      (fun i hi => ((hp.profile j).shape _ (hn i hi)).1)).symm
  filter_upwards [he.filter_mono Γ.late, Return.Odd.ordered hp Q.control Q.capacity] with n hn ho
  have hf : S.absolute.field z n = |S.field z n| := funext hn
  rw [hf]
  exact ⟨rfl, (Replica.Layer.total_abs _ _ ho.1.disjoint).symm, Replica.Layer.vacuum_abs_active (Q.control.free n) ho.2 _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
