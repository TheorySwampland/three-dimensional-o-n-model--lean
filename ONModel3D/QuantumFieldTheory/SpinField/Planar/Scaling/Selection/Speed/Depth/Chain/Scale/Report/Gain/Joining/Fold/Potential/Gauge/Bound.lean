module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Evaluate

/-! Control the Hilbert norm of the finite response by the input moment, including for vectors outside the finite box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) {H V : Layers A}


omit [Fintype A] [MeasurableSingletonClass A] in
theorem norm {X : Hilbert z} (hk : 2 ≤ k) (h : NormLE z k D X) : ‖X‖ ≤ D := by
  have he := (lp_exponent hk h).2
  simpa only [Lp.norm_def,← toReal_eLpNorm,Nat.cast_ofNat] using! he

variable [Nonempty A]
include hz in
theorem bound {X : Hilbert q} (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 2 ≤ k) (hd : 0 < δ) (hD : 0 < D) (hf : Decays q (input d k) δ D H)
    (h : NormLE q (input d k) C X) (s : ℕ) :
    ‖evaluate hc hq z s d H X‖ ≤ rough m d s D*C := by
  have hk' : 0 < k := by omega
  have hi : 0 < 2^(d+1)*k := by positivity
  have hw : NormLE q (2^(d+1)*k) C X := lp_exponent (input_le d k) h
  have hu := hw.localize hq (by omega) (combine s m)
  rw [Tier.lo,Meet.Reading.Sample.localize_apply,Meet.Reading.Sample.projection] at hu
  exact norm hk ((vary_price hc hq hz hh hp hk' hd hD hf (hu.word hi hq)).expand hk')

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
