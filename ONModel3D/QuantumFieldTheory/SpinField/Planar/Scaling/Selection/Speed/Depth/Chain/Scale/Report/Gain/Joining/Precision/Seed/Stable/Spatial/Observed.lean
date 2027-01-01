module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Blocks

/-! Use the channel estimate at a column whose spatial transform is fixed,
retaining that property for the two stationary tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open scoped Classical Topology

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η)
    {β M a n m j i ℓ : ℕ} {H δ C P D σ ε T : ℝ}

local notation "r" => Subtype.val (scale X₀.F ℓ)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Period.Magnetic
open Speed.Depth.Chain.Lookup.Symmetry

variable {c e t b₀ C₀ : ℝ}

open Critical
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Gain.Ladder (tri width_tri)

def Observed (Z₀ : A → Mass X₀.F u) (R : Replacement X₀.F u Δ σ) (mark : Fin 2 → A → ℝ)
    (ρ : Group3 →* Equiv.Perm A) (Y : A → Mass X₀.F u)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10) (hσ : 0 < σ)
    (hε : 0 < ε) (hT : 0 < T) (t b₀ : ℝ)
    (g : Cluster.Scheme X₀.F u r H δ m a) (j i n : ℕ) (C D price : ℝ)
    (K : Reference.Channel (width m) A) (hi : Meet.Mixing.Interior K) : Prop :=
  ∃ (Θ : Type) (_ : Fintype Θ) (S : Step X₀.F u Δ σ m A Θ),
    S.η = θ ∧ S.mark = mark ∧ S.r = t ∧ S.clearance = b₀ ∧
    S.op = R ∧ S.weights.Realizes K mark t ∧
    Calibration.Symmetry.Spatial.Rotates ρ S.weights ∧
    ∃ U, S.Branch (Orbit.project ρ) Y U ∧
      Calibration.Stationary.Attracts S (Orbit.project ρ) Y U ∧
      Calibration.Stationary.Stable S (Orbit.project ρ) Y Z₀ U ∧
      Matched X₀ R mark hw hθ hσ hε hT g j i n C D price (Meet.Terminal.rule hi 0) U

variable {q : ℝ} {N₀ : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {sys : System Q Δ} {G : Initial.Layout X₀.F u q}
    {R : Replacement X₀.F u Δ σ} {V : ℝ → Reader (A × Tag.Bits)}
    {hw : η.val < θ.val} {hθ : θ.val ≤ 1/10} {hσ : 0 < σ}
    {hc : e < c} {hT : 0 < T} {price : ℝ}

theorem Calibrated.observed (Z₀ : A × Tag.Bits → Mass X₀.F u) (g : Cluster.Scheme X₀.F u r H δ m a)
    (L : Reading.Sheet θ R G sys N₀) (Z : Reading.Start G θ R c e V)
    (hz : Calibrated X₀ Z₀ R Tag.mark (bits ρ) Z.trial hw hθ hσ hc hT t b₀ C₀ g j i n C D price)
    (he : 0 < e) (hb : 1 ≤ b₀)
    (K : Reference.Channel (width m) (A × Tag.Bits)) (hi : Meet.Mixing.Interior K)
    (hE : Expansion K Tag.mark Δ C₀ t)
    (hcomp : Letter.Packet.Field.Symmetry.Compatible (bits ρ) K)
    (hx : Interval.Estimate c e
      (fun y => Interval.Leg.coefficient sys (Letter.Packet.Sensor.step Δ K (V y))))
    (hv : ∀ y, |y-c| ≤ e → Interval.Leg.Cell (bits ρ) (Letter.Packet.Sensor.step Δ K (V y))) :
    Observed X₀ Z₀ R Tag.mark (bits ρ) Z.trial.base hw hθ hσ (sub_pos.mpr hc) hT t b₀ g j i n
      C D price K hi := by
  obtain ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk,hrot,hs⟩ := hz K hi hE hcomp
  have hk' : S.weights.Realizes K S.mark S.r := by rw [hm,hr]; exact hk
  have hb' : 1 ≤ S.clearance := by rw [hb₀]; exact hb
  have ha := Reading.estimate L Z S he ho hη hb' hm hk' hx hv
  exact ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk,hrot,hs ha⟩

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
