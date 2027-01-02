module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Grow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The unshifted two-leg insertion is the current in a plain
exterior. Its value uses precisely the three diagrams of the
centered arm, with the same color on both reference legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point radius)
open WordJet (Direction)
open Relay.Era.Middle.Reference (pair localSphere)
open Lag.Puncture
open Reconcile.Dynamic (dual)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {u v : ℤ} {x : Point 2}
    (hf : Fit F) (hm : Room.Margins F N)
    (h₀ : 4*F.period^v ≤ radius x)
    (h₁ : 4*F.period^v ≤ radius (x - Tile.axis (F.tone u).val))

include hf hm h₀ h₁ in
theorem clear (i : Fin 2) :
    Room.ClearAt F (diagram F N u v i) (localSphere F u v x) := by
  obtain ⟨ha,hb⟩ := small hf hm u v
  refine ⟨legal i ha,tuned F N u v i,⟨v-u,rfl⟩,?_⟩
  have ht : (F.tone (v-u)).val + F.protect * (unit F N u v).val <
      4*(F.tone (v-u)).val := by linarith only [hb,show 0 < (F.tone (v-u)).val from (F.tone (v-u)).property]
  intro j
  left
  refine ht.trans_le ?_
  rw [radius_flip]
  change Fin 2 at j
  fin_cases j
  · change _ ≤ radius ((F.tone u).val⁻¹ • x - 0)
    rw [sub_zero]
    exact scaled F u v x h₀
  change _ ≤ radius ((F.tone u).val⁻¹ • x - Pi.single 0 1)
  rw [← shifted]
  exact scaled F u v _ h₁

variable [Fintype κ] [DecidableEq κ]

include hf h₀ h₁ in
theorem reading (hp : Flow.Slot.Placement F (1/3)) (ha : Room.Ample F N F.bound)
    (b : Book κ) (L : Space Direction →ₗ[Direction] Direction) (i : Fin 2) (l : ℕ) (c : κ) :
    L (pair 0 (F.tone 0) (unit F N u v) i * current b F L (localSphere F u v x) l c) =
      grow F (observation b F L) (dual b L) (diagram F N u v i) (localSphere F u v x) l c := by
  have hc := clear hf ha.margins h₀ h₁ i
  rw [← grow_eq b L hf hc hp ha,Touch.reader_plain b L _ hf hc (plain (unit F N u v) i)]
  rw [diagram,word]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
