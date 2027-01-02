module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Reach

/-! Dependence of the insertion scale on the nearby inventory only. The joint Borel estimate uses continuity in the spherical position, uniformly in the number of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Spherical.Pressure.Convolution (inventory_card)

theorem measurable_reach (d : ℝ) : Measurable (fun p : Graph × Space => reach d p.1 p.2) := by
  refine (measurable_uncurry_of_continuous_of_measurable (u := fun y g => reach d g y)
    (reach_continuous d) ?_).comp (measurable_snd.prodMk measurable_fst)
  intro y
  refine Graph.measurable fun m => ?_
  change Measurable (fun p : Graph.Input m =>
    if Nonempty (Fin m) then min d
      (⨅ i : Fin m, max (dist y ((Graph.assemble m p).point i)) ((Graph.assemble m p).initialScale i))
    else d)
  by_cases he : Nonempty (Fin m)
  · simp only [ite_eq_left he]
    exact measurable_const.min (Measurable.iInf fun i =>
      (measurable_const.dist (Graph.measurable_point i)).max (Graph.measurable_initial i))
  simp only [ite_eq_right he]
  exact measurable_const

theorem entry_eq {i : Fin g.word.1} {j : Fin v.word.1}
    (h : Pressure.Convolution.entry g i = Pressure.Convolution.entry v j) :
    g.point i = v.point j ∧ g.initialScale i = v.initialScale j := by
  have h₁ : g.word.2 i = v.word.2 j := congrArg Prod.fst h
  have h₂ : g.pole i = v.pole j := congrArg Prod.snd h
  simp only [Graph.point,Graph.initialScale,h₁,h₂,and_self]

theorem reach_mono
    (h : ∀ i, dist y (v.point i) < d → ∃ j, Pressure.Convolution.entry v i = Pressure.Convolution.entry g j) :
    reach d g y ≤ reach d v y := by
  refine reach_lower (reach_le ..) fun i => ?_
  rcases lt_or_ge (dist y (v.point i)) d with hh | hh
  · obtain ⟨j,hj⟩ := h i hh
    obtain ⟨h₁,h₂⟩ := entry_eq hj
    rw [h₁,h₂]
    exact reach_item d g y j
  exact ((reach_le ..).trans hh).trans (le_max_left ..)

theorem inventory_pos (g : Graph) (u : Item × Space) :
    0 < inventory g u ↔ ∃ j, u = Pressure.Convolution.entry g j := by
  rw [inventory_card,Fintype.card_pos_iff]
  exact ⟨fun ⟨j⟩ => ⟨j.val,j.property.symm⟩,fun ⟨j,hj⟩ => ⟨⟨j,hj.symm⟩⟩⟩

theorem reach_inventory (h : inventory g = inventory v) (d : ℝ) (y : Space) :
    reach d g y = reach d v y := by
  apply le_antisymm <;> refine reach_mono fun i _ => ?_
  · rw [← inventory_pos,h,inventory_pos]
    exact ⟨i,rfl⟩
  rw [← inventory_pos,← h,inventory_pos]
  exact ⟨i,rfl⟩

theorem reach_separate {u : Graph} (h : inventory g = inventory v + inventory u)
    (hf : ∀ i, d ≤ dist y (u.point i)) :
    reach d g y = reach d v y := by
  apply le_antisymm
  · refine reach_mono fun i _ => ?_
    rw [← inventory_pos,h,Pi.add_apply]
    exact Nat.add_pos_left ((inventory_pos ..).mpr ⟨i,rfl⟩) _
  refine reach_mono fun i hi => ?_
  have hh := (inventory_pos g (Pressure.Convolution.entry g i)).mpr ⟨i,rfl⟩
  rw [h,Pi.add_apply] at hh
  by_cases hv : 0 < inventory v (Pressure.Convolution.entry g i)
  · exact (inventory_pos ..).mp hv
  obtain ⟨j,hj⟩ := (inventory_pos u (Pressure.Convolution.entry g i)).mp (by omega)
  rw [(entry_eq hj).1] at hi
  exact False.elim ((not_lt.mpr (hf j)) hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
