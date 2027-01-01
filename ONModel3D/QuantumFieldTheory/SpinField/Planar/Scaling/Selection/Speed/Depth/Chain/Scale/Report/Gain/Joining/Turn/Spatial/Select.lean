module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Reynolds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Selection
import Mathlib.Tactic.Positivity

/-! The same bound pays for the averaged right inverse and its composition with the unmodified magnetic graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Critical Reference
set_option maxRecDepth 4096
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology
open Acceleration.Menu
open Selection.Network.Flow.Slot (Room Mass)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] {σ r : ℝ} {θ : Wide} {j n : ℕ}
    (s : Signal A X.F u Δ σ) (q : Room X.F u θ (X.F.ratio.val^3))
    (hs : Size X.F r j n) (hw : η.val ≤ θ.val)
    {I : Type} {l : Filter I} {M b k : I → ℕ}

open Carrier.Spin (carryWord)
variable {β : Group3 →* Equiv.Perm A}

open Selection.Letter.Period.Magnetic.Report (Replacement)
variable {R : Replacement X.F u Δ σ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem full_selection {M k : ℕ → ℕ}
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point θ (q.centerLeg X.c c))
    (hm : Tendsto (fun e => (width (M e):ℝ)) atTop atTop) (hk : Tendsto k atTop atTop)
    (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in atTop, ∀ (Y : A → Mass X.F u) (hY : Bounded R mark ε H Y),
      let v := Acceleration.Menu.constant X hY
      Commutes sp e (mapAt X v q hs hw (M i) 0 (k i)) →
        ∃ T : L →L[ℝ] κ → ℝ, ‖T‖ ≤ C ∧
          ‖(v.reading q r (M i) j n 0 (k i)).graph.comp T‖ ≤ C ∧
          (∀ x, mapAt X v q hs hw (M i) 0 (k i) (T x) = x) ∧
          ∀ g x, rotate sp e g (T x) = T (turn g x) := by
  obtain ⟨C,_,hc⟩ := uniform_input X q hw hs hl hm hk mark ε H
  obtain ⟨D,hD,hd⟩ := uniform_graph X q (M := M) hl hk mark ε H r j n
  let B := turnCost sp e * C
  refine ⟨max 1 (max B (D*B)),le_max_left ..,?_⟩
  filter_upwards [hc,hd] with i h₁ h₂ Y hY v hv
  obtain ⟨T,hT,_,ht⟩ := h₁ Y hY
  have hk : 0 ≤ turnCost sp e := by unfold turnCost; positivity
  have hU : ‖symmetrize sp e T‖ ≤ B :=
    (symmetrize_norm sp e T).trans (mul_le_mul_of_nonneg_left hT hk)
  refine ⟨symmetrize sp e T,hU.trans ((le_max_left ..).trans (le_max_right ..)),?_,
    symmetrize_right sp e hv ht,symmetrize_turn sp e T⟩
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (h₂ Y hY) hU (norm_nonneg (symmetrize sp e T)) hD).trans
      ((le_max_right ..).trans (le_max_right ..)))

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
