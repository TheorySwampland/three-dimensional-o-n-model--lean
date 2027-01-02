module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Restrict

/-! Moving a packet into the larger collar leaves the field of every occupied slot unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Finset Network Network.Flow Acceleration
open Support (Space Fiber Layout)
open Letter.Period.Magnetic
open Initial (Tested)
open Exterior (Reading Separate product_separate)
open Register (Packet support)
open Cluster (Scheme site)
open Translation.Reversal.Direct
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {D : Finset (Finset Site)} (g : Scheme F u r H δ m n)
    (η : Wide) (h : Packet H D)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

local notation "v₀" => r*(1/2+δ)
local notation "site₀" => site h
local notation "layout₀" => Stack.layout g h
local notation "lift₀" => Bundle.extend F r g.room

theorem lifted_separate {T : Space F u r (Register.support D) →L[ℝ] ℝ} (ht : Tested T) :
    Separate (fun x : ∀ i, Space F (v₀) r (site₀ i) =>
      T ((layout₀).product η g.protect g.small (fun i => lift₀ (site₀ i) (x i)))) := by
  intro b i
  let x := fun j => lift₀ (site₀ j) (b j)
  obtain ⟨p,hp⟩ := Turn.tested_slot layout₀ η g.protect g.small ht x i
  have he (z) : (fun j => lift₀ (site₀ j) (update b i z j)) =
      update x i (lift₀ (site₀ i) z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    simp [x,hj]
  have ht' : Tested (fun z =>
      T ((layout₀).product η g.protect g.small (update x i (lift₀ (site₀ i) z)))) := by
    simp only [Bundle.extend,Start.includeCell]
    exact ⟨_,fun z => (hp (lift₀ (site₀ i) z)).trans (N.eval_reindex _ _ z p)⟩
  obtain ⟨q,hq⟩ := ht'
  refine ⟨q,fun z => ?_⟩
  exact (congrArg (fun t => T ((layout₀).product η g.protect g.small t)) (he z)).trans (hq z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
