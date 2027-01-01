module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Moving.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Kernel

/-! The rank upper bound and the real word identities apply on a
single neighbourhood. No additional regularity of the individual
eigenvectors is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Network Network.Flow Filter Stress
open Eliminate (low)
open Critical.Interaction (Kernel UnitTwoPoint)
open Spherical (Data Arbitrary)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedKernel)
open Mark (Space Book Similar Agrees Keeps Balanced Dilates moment Center)
open scoped Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} {η : Wide} {k : ℕ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

structure RealLaw (K : Kernel 2) (δ : ℝ) {v : Table.Map X.F.Tone}
    (t : Interpret.Stamp X.h X.m.a X.o v) : Prop where
  agrees : Agrees t.L K δ
  similar : Similar t.L
  invariant : Mark.Orbit.Invariant t.b ℝ
  keeps : ∀ a, Keeps t.L a
  balanced : Balanced t.L
  center : Center t.L X.F.ends.unit (X.F.ends.unit.val^(-δ))
  dilates : Dilates (moment t.L) X.F.ratio (X.F.ratio.val^δ)⁻¹

theorem magnetic_along {I : Type*} {l : Filter I} [l.NeBot] {K : I → Kernel 2}
    {δ : I → ℝ} {P : I → FieldLaw 2} {v : I → Table.Map X.F.Tone}
    {ν : Collision.State} (s : Spectrum Q Δ) (h : Gap σ Q Δ d)
    (ha : Sample ν (normalizedKernel Q)) (hf : Fusion.Odd.Full (normalizedKernel Q) Δ)
    (hk : 0 < k) (hc : Arbitrary l K δ Q Δ) (hs : ∀ᶠ i in l, Data (P i) (K i) (δ i))
    (ht : ∀ᶠ i in l, UnitTwoPoint (K i) (δ i)) (hv : Tendsto v l (𝓝 X.base))
    (hδ : Tendsto δ l (𝓝 Δ)) :
    ∀ᶠ i in l, ∀ t : Interpret.Stamp X.h X.m.a X.o (v i),
      X.RealLaw (K i) (δ i) t → X.Magnetic σ k (v i) t := by
  have hp : Δ < Δ+2*σ := by linarith only [h.positive]
  have hq : Δ+2*σ < Δ+4*σ := by linarith only [h.positive]
  have hb : 1 < X.F.ratio.val := one_lt_pow₀ X.F.period_gt X.F.long_pos
  have hr := Spherical.Cell.upper s hc hp hq h.spectrum hs
  have hn := Spherical.Cell.first s ha hf
  filter_upwards [hs,ht,hv.eventually (Leading.sensor X),hr,hδ.eventually (gt_mem_nhds hp)]
    with i hi hu hz he hd t hw
  obtain ⟨hg,hm⟩ := hz t hw.agrees (Mobius.Table.symmetric hi.conformal) hu
  refine ⟨hw.similar,hw.invariant,hw.keeps,hw.balanced,?_,hk,?_,?_⟩
  · let _ := he.1
    rw [hg]
    exact Leading.actual hi hw.agrees hw.similar (Spherical.Symmetry.smooth hi) hu hw.balanced
      hb (s.positive.trans hp) hd (he.2.trans hn) hw.dilates
  · rw [hg]
    exact Leading.diagonal hw.agrees (Mobius.Table.symmetric hi.conformal) hu X.F k
  rw [hm]
  exact hw.center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
