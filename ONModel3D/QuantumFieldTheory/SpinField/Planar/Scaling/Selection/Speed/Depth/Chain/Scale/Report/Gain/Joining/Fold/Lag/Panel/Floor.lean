module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Ordinal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope

/-! Get the real reference floors from the actual parent sensor at the starting time. The same bound then applies at every available moved center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter MeasureTheory NonGaussian Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report (layers)
open Selection.Observation.Estimate
open Meet.Weight (actual)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ψ : RealTest} {e : Tag.Gain}
    {m : ℕ} {ξ δ ζ : ℝ} {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {K : Channel (width m) (A × Tag.Bits)} {hK : Meet.Mixing.Interior K}
    {l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}

theorem sensor_floors (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ δ)
    (hζ : 0 < ζ) (hw : Meet.PositiveScale l w) (hJ : Depth.Common l w J)
    (hs : Exchange.Sensors ν ψ e ξ δ hK β (layers Z) l (actual w J)) :
    Floors l Z (scaled ζ Tag.mark) := by
  obtain ⟨L₀,_,D₀,_,M,hM,he⟩ := Relay.Restore.Terminal.reference hν hf hζ
  refine ⟨D₀,M,zero_le_one.trans hM,?_⟩
  have ht := (Contact.room hw hJ.nonneg hJ.room).interior 1
  filter_upwards [ht,hw.large,hs L₀] with s ht₀ h₀ hs₀ d hd
  have hu := Meet.lower_depth w 1 s
  rw [Nat.cast_one,one_mul] at hu
  have hm : 0 < actual w J s :=
    (Nat.one_le_cast.mp (h₀.trans hu)).trans ht₀
  obtain ⟨L,hL,P,Q,_,hQ,_⟩ := hs₀ 0 hm
  have hc : L ≤ combine m L := Nat.le_add_left ..
  have hp := he (hL.trans hc) hQ d hd
  simpa only [layers,move,Nat.cast_zero,neg_zero,add_zero,
    Int.toNat_natCast,RealLeg] using! hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
