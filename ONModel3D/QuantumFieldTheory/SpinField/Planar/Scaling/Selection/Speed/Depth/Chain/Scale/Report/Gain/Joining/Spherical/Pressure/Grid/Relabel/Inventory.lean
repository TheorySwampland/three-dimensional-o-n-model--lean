module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reprice

/-! The size and price on every activation level depend only on
the inventory of the registered graph. This includes repeated poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel

open Network Network.Flow Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Spherical.Projection.Registration (Model)
open Atlas (Cell)
open Mixed (Graph)
open Pressure.Convolution (inventory lift project Symmetric reprice)
open Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Acceleration.Start.Global (atom)
open Acceleration.Start.Global.Seed (Located)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a b θ : Wide} {r B α : ℝ}

set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024

local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "σ" => (1/(n:ℝ))

variable {g h : Graph} (e : inventory g = inventory h)
include e

theorem valid {I : Type} {p : I → Atlas.Space} {A : Finset I}
    (hg : M.Valid p r A g) : M.Valid p r A h := by
  obtain ⟨f,hf⟩ := Convolution.reorder_of_inventory e
  exact Graph.valid_perm f (fun i => congrArg Prod.fst (hf i))
    (fun i => congrArg Prod.snd (hf i)) hg

theorem gap (s : ℝ) : g.gap s = h.gap s := by
  obtain ⟨f,hf⟩ := Convolution.reorder_of_inventory e
  have hw (i) : g.word.2 i = h.word.2 (f i) := congrArg Prod.fst (hf i)
  have hp (i) : g.pole i = h.pole (f i) := congrArg Prod.snd (hf i)
  have hv : Atlas.Gap.cover g.point g.initialScale = Atlas.Gap.cover h.point h.initialScale := by
    funext v
    unfold Atlas.Gap.cover
    refine Set.iUnion_congr_of_surjective f f.surjective fun i => ?_
    simp only [Graph.point,Graph.initialScale,hw,hp]
  simp only [Graph.gap,Atlas.Gap.total,Atlas.Gap.density,Atlas.Gap.mass,hv]

theorem multiplicity : g.word.1 = h.word.1 ∧ count g.word.2 = count h.word.2 := by
  obtain ⟨f,hf⟩ := Convolution.reorder_of_inventory e
  have hw (i) : g.word.2 i = h.word.2 (f i) := congrArg Prod.fst (hf i)
  refine ⟨by simpa using Fintype.card_congr f,?_⟩
  unfold count
  rw [← Equiv.sum_comp f]
  simp only [hw]

theorem price (M : Model F) (s : ℝ) (u : Wide) :
    Surface.price M s u g = Surface.price M s u h := by
  obtain ⟨hn,hc⟩ := multiplicity e
  simp only [Surface.price,Surface.size,Model.extent,hc,hn,gap e]

theorem original_price (M : Model F) (s : ℝ) :
    M.price s g = M.price s h := by
  obtain ⟨hn,hc⟩ := multiplicity e
  simp only [Model.price,Model.extent,hc,hn,gap e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Relabel
end
