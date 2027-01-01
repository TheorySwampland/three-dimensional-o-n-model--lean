module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Tail

/-! Obtain decay of the signed prediction from the heat estimate on the given cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Track fraction shrink shrink_eq within beyond band
  tiled component_mem add_tangent variation_cost)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Meet.Reading (Hilbert)
open Carrier.Balance (NormLE FixedOn)
open Spectrum (Base Admitted)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n k j r t : ℕ} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {x : Base β K q} {F : Hilbert q}
    {R s : Spacing} {α κ d D c C b B e E : ℝ}
    {H X Z : Field 2 → ℝ} {V : Field 2 → A → ℝ} {Y : ℕ → Field 2 → ℝ}

open Letter.Packet.Field.Model (ball)
open Spherical
open Critical.Interaction (Kernel)

open Joining.Packet.Scene (word)

namespace Scene

variable (v : Scene x R κ) {L : Kernel 2} {U : Source}

omit [Nonempty A] in
theorem fades_of_high {u : Spherical.Data v.μ L v.Δ} {hg : Generates U v.μ}
    (ha : 0 ≤ α) (hC : 1 ≤ C) (hd : Heat.Decay u hg R m α (2*k) C)
    (hh : Heat.High u hg (v.cylinder (word x n F)) α) : v.Fades n F k α C := by
  intro t ht Y hy hp i
  have hs : (shrink (ball n) (extent m t)).val ≤ R.val := by
    rw [div_eq_mul_inv] at ht
    exact ht.le.trans (half_le_self R.property.le)
  have hf := (hh.predict_scale _ v.separated hs hp).fades ha
  refine (hd v.separated Y hy hf i).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (Real.rpow_nonneg (fraction m).property.le _) i)) (zero_le_one.trans hC)
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  apply ENNReal.toReal_mono (hp.local.mem v.μ ↑(4*k:ℕ)).ne
  exact eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast (show 2*k ≤ 4*k by omega))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
