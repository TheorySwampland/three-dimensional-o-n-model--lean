module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Region

/-! Assign a new root point to its unique mother cell if that cell names an unvisited pin. The decision depends on the current visited set and the physical coordinate only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Metric Network
open Network.Volume (Space center dist_center unitVolume unitVolume_pos ball_volume)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Start.Local (site region site_measurable region_measurable)
open scoped Classical ENNReal
variable {r u v : ℝ} {y : Space} {x : Site} {M V : Finset Site}

def owner (M : Finset Site) (S : Finset ↥M) (i : Site) : Option ↥M :=
  if h : i ∈ M then if (⟨i,h⟩ : ↥M) ∈ S then none else some ⟨i,h⟩ else none

theorem owner_iff (S : Finset ↥M) (i : Site) (z : ↥M) :
    owner M S i = some z ↔ i = z.val ∧ z ∉ S := by
  by_cases h : i ∈ M
  · rw [owner,dite_eq_left h]
    by_cases hh : (⟨i,h⟩ : ↥M) ∈ S
    · rw [ite_eq_left hh]
      refine iff_of_false (by simp) (fun ht => ht.2 ?_)
      rwa [← show (⟨i,h⟩ : ↥M) = z from Subtype.ext ht.1]
    rw [ite_eq_right hh,Option.some.injEq]
    exact ⟨fun he => ⟨congrArg Subtype.val he,he ▸ hh⟩,fun he => Subtype.ext he.1⟩
  rw [owner,dite_eq_right h]
  exact iff_of_false (by simp) (fun ht => h (ht.1.symm ▸ z.property))

def choose (r : ℝ) (M : Finset Site) : Decision ↥M where
  pick S w := owner M S (site r w.2)
  measurable S i := ((site_measurable r).comp measurable_snd)
    (Set.to_countable {x | owner M S x = i}).measurableSet
  fresh S _ i he := ((owner_iff S _ i).mp he).2

theorem choose_iff (S : Finset ↥M) (w : Flow.Family) (y : Space) (i : ↥M) :
    (choose r M).pick S (w,y) = some i ↔ site r y = i.val ∧ i ∉ S :=
  owner_iff S _ _

theorem choose_none (S : Finset ↥M) (w : Flow.Family) (hy : site r y ∉ M) :
    (choose r M).pick S (w,y) = none := dite_eq_right hy

theorem choose_seen (S : Finset ↥M) (w : Flow.Family) (i : ↥M)
    (hi : site r y = i.val) (hs : i ∈ S) :
    (choose r M).pick S (w,y) = none := by
  change owner M S (site r y) = none
  rw [hi,owner,dite_eq_left i.property,ite_eq_left hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
