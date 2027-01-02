module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Realize the inner response by the very same seam stage, contact plan and bulk kernel as those of the already active graph. -/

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

def innerRegion (r u v : ℝ) (i : Site) : Set (Flow.Family × Network.Volume.Space) :=
  {z | z.2 ∈ Cell.core r u v i}

theorem innerRegion_measurable (r u v : ℝ) (i : Site) :
    MeasurableSet (innerRegion r u v i) :=
  (Cell.measurable_core r u v i).preimage measurable_snd

def single (v : ℝ) (i : Site) :
    Bare G u r {i} η θ (Stage.rate G T b r d M + m) :=
  A.bare h hs hb hw (innerRegion_measurable r u v i) {i}

def coreRate (G : Frame κ) (r u v : ℝ) :=
  max 1 (2^3 * eraseCost G * (Cell.size r u v ^ 3 * Volume.unitVolume)⁻¹)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem coreRate_one (G : Frame κ) (r u v : ℝ) : 1 ≤ coreRate G r u v :=
  le_max_left _ _

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
include hu hv hg in
theorem coreRate_bound (G : Frame κ) (hr : 0 < r) (i : Site) :
    2^3 * eraseCost G * |(volume.real (Cell.core r u v i))⁻¹| ≤ coreRate G r u v := by
  rw [abs_of_pos (inv_pos.mpr (Cell.volume_pos hr hu hv hg i))]
  exact (mul_le_mul_of_nonneg_left (Cell.density_le hr hu hv hg i)
    (mul_nonneg (by positivity) (eraseCost_pos G).le)).trans (le_max_right _ _)

include hu hg in
theorem passive_le : v ≤ u := by linarith only [hu,hg]

def rate (G : Frame κ) (T : Tuning κ) (b r u v : ℝ) (d : ℕ) (M : Rates)
    (m : ℝ) (θ χ : Wide) (P Q : ℝ) :=
  letterRate θ χ (coreRate G r u v) (Stage.rate G T b r d M + m) M.bulk P Q

def step (U : ℝ → Space G v r {i}) :=
  letter (single A h hs hb hw v i) (RealArc.bulk_law e Z hc vel h hs hb)
    hχ (passive_le hu hg) (Cell.measurable_core r u v i) U

theorem step_law (U : ℝ → Space G v r {i}) (t : ℝ) :
    Law G T u r b η θ (step A h hs hb hw hχ hu hg U t) :=
  letter_law (single A h hs hb hw v i) (RealArc.bulk_law e Z hc vel h hs hb)
    hχ (passive_le hu hg) (Cell.measurable_core r u v i) U t

def stepGerm (gU : Motion P Q U) :
    Germ (rate G T b r u v d M m θ χ P Q) (step A h hs hb hw hχ hu hg U) :=
  letterGerm (single A h hs hb hw v i) (RealArc.bulk_law e Z hc vel h hs hb)
    hχ (passive_le hu hg) (Cell.measurable_core r u v i)
      (coreRate_one G r u v) (coreRate_bound hu hv hg G hb.spacing i)
      A.stage.bulk_one (NNReal.coe_pos.mp ((norm_nonneg _).trans_lt A.stage.bulk_small))
      A.stage.bulk gU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
