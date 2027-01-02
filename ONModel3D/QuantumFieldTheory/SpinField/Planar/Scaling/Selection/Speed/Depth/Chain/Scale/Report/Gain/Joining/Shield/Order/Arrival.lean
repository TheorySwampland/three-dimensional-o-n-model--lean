module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Domain

/-! The physical history remains measured and compatible on all sampled values for the same initial signed graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Filter Acceleration
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000


open Final.Frozen (Measured Compatible View)
open Final.Frozen.Native (physical actual)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Calibration.High.Interpret (Stamp)
open Translation.Reversal.Direct (domain)
open Acceleration.Support (Space)
open Final.Fair (SlotIndex)

variable {N₀ : ℕ} {W S : Finset Site} {ℓ : Filter ℝ}
    {y : ∀ W : Finset Site, ℝ → Space X₀.F u r (S ∪ W)}

local notation "U₀" => domain m N₀

def physicalAt (N₀ : ℕ) (curve : ℝ → Table.Map X₀.F.Tone) (S : Finset Site)
    (y : ∀ W : Finset Site, ℝ → Space X₀.F u r (S ∪ W))
    (W : Finset Site) (t : ℝ) : Finset SlotIndex → View X₀.F u r → ℝ :=
  Final.Frozen.Native.physical (X₀ := X₀) g N₀ curve t (y W t)

theorem physical_measure (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hd : (width m:ℝ) = X₀.F.ratio.val^(a+n))
    (hℓ : ℓ ≤ 𝓝[≠] 0)
    (hp₀ : ∀ᶠ t in ℓ, ∃ p : Stamp X₀.h X₀.m.a X₀.o (curve t), Mark.Similar p.L) :
    (∀ᶠ t in ℓ, Measured X₀.F u r m H (U₀) (S ∪ W) N₀
      (physicalAt g N₀ curve S y W t)) ∧
    (∀ᶠ t in ℓ, Compatible g η (X₀.arc n (curve t)) (U₀) (S ∪ W) N₀
      (physicalAt g N₀ curve S y W t)) := by
  rw [← eventually_and]
  filter_upwards [hp₀,(Final.Frozen.Native.actual g hd ha h₀).filter_mono
    (hℓ.trans nhdsWithin_le_nhds)] with t ht h
  obtain ⟨p,hp⟩ := ht
  exact h p hp (U₀) N₀ (S ∪ W) (y W t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
