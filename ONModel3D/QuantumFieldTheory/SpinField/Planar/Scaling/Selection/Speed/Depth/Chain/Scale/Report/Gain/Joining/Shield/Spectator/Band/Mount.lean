module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Shift

/-! Use the actual selected inner words on the moving field, translated to their own pin sites. The price also controls their explicit derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Filter Network Network.Flow
open Network.Flow.Slot (Mass scale)
open Scaling.Selection.Letter.Period.Magnetic.Report (Grading)
open Recovery.Letter (Word)
open Precision.Chart.Child (inside packed packed_lt word)
open Acceleration.Support (Space)
open Acceleration.Start (move move_bound includeCell drop)
open scoped Classical Topology

variable {κ B A J : Type} {F : Frame κ} {u : ℝ} {m : ℕ}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (ℓ : ℕ) (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect)
    (χ : Wide)
local notation "r" => Subtype.val (scale F ℓ)
local notation "v" => (r * Precision.Chart.Child.inside m u)

def mounted (Z : ℝ → A → Mass F u) (p : Word A m) (i : Site) (t : ℝ) :
    Space F v r {i} :=
  Acceleration.Start.move F v r i (packed ℓ D hu hp χ (Z t) p)

variable [Fintype A]

def takeAt (p : Word A m) (i : Site) :
    (Word A m → Space F v r {0}) →L[ℝ] Space F v r {i} :=
  (Acceleration.Start.move F v r i).comp (ContinuousLinearMap.proj p)

theorem takeAt_bound (p : Word A m) (i : Site) :
    ‖takeAt (F := F) (u := u) ℓ p i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro t
  rw [one_mul]
  exact ((Acceleration.Start.move F v r i).le_of_opNorm_le (Acceleration.Start.move_bound i) (t p)).trans
    ((one_mul _).le.trans (norm_le_pi_norm t p))

set_option maxHeartbeats 950000 in
theorem mounted_motion {Z : B → A → Mass F u} (hZ : AnalyticAt ℝ Z 0)
    (δ : J → B) (hd : ∀ j, ‖δ j‖ ≤ 1) :
    ∃ K ≥ (1:ℝ), ∃ L ≥ (1:ℝ), ∀ j p i, Nonempty (Motion K L
      (mounted ℓ D hu hp χ (fun t => Z (t • δ j)) p i)) := by
  obtain ⟨K,hK,L,hL,h⟩ := motion (Precision.Chart.Child.packed_analytic ℓ D hu hp χ hZ) δ hd
  exact ⟨K,hK,L,hL,fun j p i => h j _ (takeAt ℓ p i) (takeAt_bound ℓ p i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
