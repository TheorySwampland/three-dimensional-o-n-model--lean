module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Blocks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Packet

/-! Restrict synchronized ternary data to the actual depths of the block
iteration. Equality of the odd widths gives equality of the lattice index. -/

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

namespace Bare.Rooted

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

theorem period_width {w : ℕ} (hp : X₀.F.period = (3:ℝ)^w) :
    X₀.F.period = width (tri w) := by
  rw [width_tri,Nat.cast_pow,Nat.cast_ofNat,hp]

theorem ternary_level {w l : ℕ} (hp : X₀.F.period = (3:ℝ)^w) (hl : 0 < l) :
    level X₀ (tri w) l = tri (w*(X₀.F.long*l)) := by
  have he : (width (level X₀ (tri w) l):ℝ) =
      (width (tri (w*(X₀.F.long*l))):ℝ) := by
    rw [level_eq X₀ (period_width X₀ hp) hl,width_tri,Nat.cast_pow,Nat.cast_ofNat,pow_mul,
      ← hp,pow_mul]
    rfl
  have hn : width (level X₀ (tri w) l) = width (tri (w*(X₀.F.long*l))) := Nat.cast_injective he
  unfold width at hn
  omega

theorem ternary {w : ℕ} (hp : X₀.F.period = (3:ℝ)^w) (a : ℕ) {f : ℕ → Prop}
    (h : ∀ᶠ j in atTop, f (tri j)) :
    ∀ᶠ n in atTop, f (level X₀ (tri w) (a+n)) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (fun hh => X₀.F.period_gt.ne' (hp.trans (by rw [hh,pow_zero])))
  have ht : Tendsto (fun n => w*(X₀.F.long*(a+n))) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_left n a).trans
      ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero X₀.F.long_pos)).trans
        (Nat.le_mul_of_pos_left _ hw))) tendsto_id
  filter_upwards [ht.eventually h,eventually_gt_atTop 0] with n hn hpos
  rw [ternary_level X₀ hp (show 0 < a+n by omega)]
  exact hn

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
