module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Block

/-! At a fixed delay the block indices still tend to infinity. Their widths
are exact integer powers of the original lattice period. -/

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

theorem levels (hβ : X₀.F.period = width β) (a : ℕ) :
    Tendsto (fun n => level X₀ β (a+n)) atTop atTop ∧
      ∀ᶠ n in atTop, ∃ l : ℤ, (width (level X₀ β (a+n)):ℝ) = X₀.F.period^l := by
  have ht : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n a) tendsto_id
  have hw := (Menu.level_limit X₀ hβ).comp ht
  constructor
  · refine tendsto_atTop.2 fun m => ?_
    filter_upwards [hw.eventually_ge_atTop (width m : ℝ)] with n hn
    have h : width m ≤ width (level X₀ β (a+n)) := by
      change (width m:ℝ) ≤ (width (level X₀ β (a+n)):ℝ) at hn
      exact_mod_cast hn
    unfold width at h
    omega
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨((X₀.F.long*(a+n):ℕ):ℤ),?_⟩
  rw [level_eq X₀ hβ (by omega),zpow_natCast,pow_mul]
  rfl

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
