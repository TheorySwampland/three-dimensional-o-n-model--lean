module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Add the finite collection of source errors before choosing a common moment for the background and column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Power (extract weight center)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η e D c C : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k : ℕ} {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H V : Layers A}

open Meet (PositiveScale)
open Actual.Polynomial (Converges)

variable {I : Type} {l : Filter I} {y : I → ℝ}
    {hz : ∀ S x, 0 < entries z S x} {hh : Homogeneous z}

theorem summed_add {X Y : Layers A} (hX : Converges z X (summed z X))
    (hY : Converges z Y (summed z Y)) :
    Converges z (X+Y) (summed z (X+Y)) ∧ summed z (X+Y) = summed z X + summed z Y := by
  have h : Converges z (X+Y) (summed z X + summed z Y) := by
    refine (hX.add hY).congr_fun fun i => ?_
    simp only [Pi.add_apply,← Meet.Correction.expand_apply,map_add]
  have he : summed z (X+Y) = summed z X + summed z Y := h.tsum_eq
  exact ⟨he.symm ▸ h,he⟩

def moment : ℕ → ℕ → ℕ
  | 0,_ => 2
  | d+1,k => max (moment d k) (Variation.need d (2*k))

theorem moment_two (d k : ℕ) : 2 ≤ moment d k := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (le_max_left ..)

def Controlled (hh : Homogeneous z) (hz : ∀ S x, 0 < entries z S x) (k : ℕ)
    (e a b : ℝ) (X : Layers A) : Prop :=
  Converges z X (summed z X) ∧ ApproxShifts hh hz (2*k) e a b (summed z X)

theorem Controlled.zero (hh : Homogeneous z) (hz : ∀ S x, 0 < entries z S x)
    (hk : 1 ≤ k) {a b e : ℝ} (he : 0 < e) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Controlled hh hz k e a b 0 := by
  have hs : summed z 0 = 0 := by simpa only [zero_smul] using (summed_scale (p := z) 0 0)
  refine ⟨Converges.layers he (Tier.zero_decays (by decide)),?_⟩
  have hw := Tier.constant_shifts (d := e) hh (by omega : 1 ≤ 2*k) 0
  rw [zero_smul] at hw
  rw [hs]
  exact (ApproxShifts.of_layers hz (by omega) he hw
    (by rw [sub_self]; exact NormLE.zero _ _)).mono le_rfl (by rwa [mul_zero]) hb

theorem Controlled.add {d e a b c f : ℝ} {X Y : Layers A}
    (hX : Controlled hh hz k d a b X) (hY : Controlled hh hz k e c f Y) (hk : 1 ≤ k) :
    Controlled hh hz k (min d e) (a+c) (b+f) (X+Y) := by
  obtain ⟨hs,ht⟩ := summed_add hX.1 hY.1
  refine ⟨hs,?_⟩
  rw [ht]
  exact (hX.2.mono (min_le_left ..) le_rfl le_rfl).add
    (hY.2.mono (min_le_right ..) le_rfl le_rfl) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
