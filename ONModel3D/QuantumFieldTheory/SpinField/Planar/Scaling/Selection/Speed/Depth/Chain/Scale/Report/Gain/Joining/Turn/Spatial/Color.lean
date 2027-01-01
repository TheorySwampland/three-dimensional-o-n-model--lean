module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Repriced

/-! A change of norm on the same magnetic representation preserves the strong action on the original two colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Letter.Period.Magnetic.Recovery (reprice reprice_tested reprice_point)
variable {θ : Wide}

theorem Same.reprice_map {x y : Mass F u} (h : Same θ x y) (hw : η.val ≤ θ.val) :
    Same η (reprice (le_refl u) hw x) (reprice (le_refl u) hw y) := by
  intro L ht hp
  let A := reprice (F := F) (le_refl u) hw
  have hL : Tested (L.comp A) := by
    obtain ⟨T,hT⟩ := ht
    obtain ⟨V,hV⟩ := reprice_tested (le_refl u) hw T
    exact ⟨V,fun z => (hT _).trans (hV z)⟩
  refine h _ hL ?_
  intro a b he
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  dsimp only [A]
  rw [reprice_point,reprice_point]
  exact hp _ _ he

theorem Spins.weaken {f : Fin 2 → Mass F u} (hf : Spins θ f) (hw : η.val ≤ θ.val) :
    Spins η (reprice (le_refl u) hw ∘ f) := by
  intro g i
  simp only [Function.comp_apply,Experiment.Price.pushed_reprice,← map_smul
    (Letter.Period.Magnetic.Recovery.reprice (F := F) (le_refl u) hw)]
  exact (hf g i).reprice_map hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
