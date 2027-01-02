module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Actual

/-! Choose a common radius for the whole finite visiting decision. Its cost has already been fixed by the physical stage before either the marked set or its assignment is given. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow MeasureTheory Filter
open Network.Flow.Room (Ample)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Support (Space Fiber Carrier)
open Precision.Seed (Bare)
open scoped Classical Topology NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {Z : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e Z hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (hχ : θ.val < χ.val)
    (hu : r/2 ≤ u) (hv : 0 ≤ v) (hg : u+v < r) {P Q : ℝ}
    {i : Site} {U : ℝ → Space G v r {i}} {ρ : ℝ≥0}

def input (gU : Motion P Q U) (hρ : (stepGerm A h hs hb hw hχ hu hv hg gU).Room ρ) :
    Input G T u r b η θ (rate G T b r u v d M m θ χ P Q) ρ 0 :=
  (stepGerm A h hs hb hw hχ hu hv hg gU).input (step_law A h hs hb hw hχ hu hg U) hρ

theorem family_room {I : Type} [Finite I] {siteOf : I → Site}
    {Y : ∀ j, ℝ → Space G v r {siteOf j}} (gY : ∀ j, Motion P Q (Y j)) :
    ∃ ρ > (0:ℝ≥0), ∀ j, (stepGerm A h hs hb hw hχ hu hv hg (gY j)).Room ρ :=
  Germ.together (fun j => stepGerm A h hs hb hw hχ hu hv hg (gY j))

include A h hs hb hw hχ in
theorem rate_one (v : ℝ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    1 ≤ rate G T b r u v d M m θ χ P Q := by
  have hB := (single A h hs hb hw v 0).one
  have hh := factor_one hB (sub_pos.mpr hχ)
  have he : 1 ≤ responseRate θ χ (Stage.rate G T b r d M + m) P Q :=
    hQ.trans (le_add_of_nonneg_right (mul_nonneg zero_le_two
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hh hP))))
  exact (one_le_mul_of_one_le_of_one_le (coreRate_one G r u v) he).trans
    (le_add_of_nonneg_right (mul_nonneg zero_le_two
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le A.stage.bulk_one hP))))

set_option maxHeartbeats 900000 in
theorem input_coeff (gU : Motion P Q U)
    (hρ : (stepGerm A h hs hb hw hχ hu hv hg gU).Room ρ) (j : ℕ) :
    (input A h hs hb hw hχ hu hv hg gU hρ).expansion.z j =
      center G u r i θ (Cell.measurable_core r u v i) (Cell.density r u v i)
        (direct G r i hχ (passive_le hu hg) (gU.slope.z j) +
        ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j,
          localStep (single A h hs hb hw v i) hχ (passive_le hu hg) p.1 (gU.original.z p.2)) +
      ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal j,
        edge G v r i χ (Cell.measurable_core r u v i).compl
          (bundle (A.stage.bulk.normal p.1)) (gU.original.z p.2) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
