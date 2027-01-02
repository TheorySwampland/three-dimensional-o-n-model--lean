module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Local

/-! Recover the original translated column exactly at the base point and pin its field input to the selected physical curve. -/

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

open Acceleration.Bundle (move_include move_drop)

theorem mounted_zero {Z : ℝ → A → Mass F u} {Y : A → Mass F u} (hZ : Z 0 = Y)
    {θ : Wide} (hw : θ.val ≤ χ.val) (p : Word A m) (i : Site) :
    includeCell F r (packed_lt (F := F) (m := m) ℓ hu).le (Finset.Subset.refl {i})
      (drop F v r {i} hw (mounted ℓ D hu hp χ Z p i 0)) =
      Acceleration.Start.move F (r/2) r i (drop F (r/2) r {0} hw (word ℓ D hu hp χ Y p)) := by
  rw [mounted,move_drop,move_include,Precision.Chart.Child.recover_arc ℓ D hu hp Y hw hZ p]

variable [Fintype A]

set_option maxHeartbeats 950000 in
theorem mounted_curve {η : Wide} {U : Table.Map F.Tone → A → Mass F u}
    {x₀ : Table.Map F.Tone} {x : B → Table.Map F.Tone}
    (hU : AnalyticAt ℝ (fun y => U (F.widen η.val χ.val y)) x₀)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = x₀)
    (δ : J → B) (hd : ∀ j, ‖δ j‖ ≤ 1) :
    ∃ K ≥ (1:ℝ), ∃ L ≥ (1:ℝ), ∀ j p i, Nonempty (Motion K L
      (mounted ℓ D hu hp χ
        (fun t => U (F.widen η.val χ.val (x (t • δ j)))) p i)) :=
  mounted_motion ℓ D hu hp χ (hU.comp_of_eq hx h₀) δ hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
