module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Vacuum

/-! The physical cylinder of the complete chart has the exact unmarked one-sided partition. The positions and the scale remain the ones supplied by the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset hiding expect
open MeasureTheory Reference Reflect.Readout Network Network.Flow
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {m : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ : ℝ}

open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Cylinder (read)
open Acceleration.Support (Space)
open Precision.Chart.Child (display)
open Precision.Probe (Direct)
open Precision.Visit (chartLayout)
open Slot (scale Mass)
open Mirror (mixture pack display_pack)
variable {κ : Type} {F : Frame κ} {θ : Wide} {hA : 1 ≤ F.protect}
    {o : F.Tables} {ℓ M : ℕ} {hs : (scale F ℓ).val/2 < 1/2}
variable {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => Space F ((scale F ℓ).val/2) (scale F ℓ).val {0}) ℝ}
    (q : Word A m → Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})

set_option maxHeartbeats 1200000

variable (hd : Direct θ hA o ℓ hs M O) (hp : Positive T τ)
    (hq : ∀ x : ↥(box M) → Word A m, O (fun i => q (x i)) =
      Precision.Chart.exposed T τ (box M) x)

include hp hq

theorem at_chart :
    O (fun i => mixture q (Precision.Chart.price T τ) i.val) = (T.partition τ).re :=
  partition (V := box M) (E := fun _ => Space F ((scale F ℓ).val/2) (scale F ℓ).val {0}) O (fun _ => q) hp hq

include hd in
theorem trial :
    ∃ (N : ℕ) (hV : box M ⊆ box N)
      (hm : (Recovery.Letter.Bump.mesh N).val ≤ (scale F ℓ).val)
      (hb : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p)
      (hv : Precision.Visit.radius M N < 1/2),
      let D := chartLayout ℓ hV hm hb (Precision.Visit.border hV)
      let R := Letter.Period.Magnetic.Cylinder.read hA hv θ o (F.slice o θ.width)
      O = display ℓ θ hA hs D R ∧
      R (pack ℓ θ hA hs D (fun i => mixture q (Precision.Chart.price T τ) i.val)) =
        (T.partition τ).re := by
  obtain ⟨N,hV,hm,hb,hv,rfl⟩ := hd
  refine ⟨N,hV,hm,hb,hv,rfl,?_⟩
  rw [← display_pack]
  exact at_chart q hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
