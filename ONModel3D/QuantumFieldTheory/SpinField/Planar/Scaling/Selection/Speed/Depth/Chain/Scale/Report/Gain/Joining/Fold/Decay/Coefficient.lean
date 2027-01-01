module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Read
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The table moment of the real coefficient functions is equivalent
to the whole jet estimate up to the number of coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

open PowerSeries WordJet WordJet.Refine WordJet.Shield
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment attach)
open Marginal.Correction (stack reciprocal)
variable {d e s : ℕ} {F : Word A M → Direction} {p : Letters A}
  {hp : ∀ S x, 0 < entries p S x}

def layer (F : Word A M → Direction) (d : ℕ) : Test A M := fun x => coeff d (F x)

theorem coeff_norm (hr : 0 < r) (h : BoundedJet (table p hp (box M)) k r B F)
    (hd : d ≤ k) : normAt p r (layer F d) ≤ B := by
  apply (Update.Ring.moment_iff hp hr _).mp
  unfold BoundedJet at h
  refine h.dom fun x => ?_
  rw [abs_of_nonneg (apply_nonneg ..)]
  simpa only [layer,testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 hd (F x)

theorem combine_slices (hr : 0 < r) (hb : 0 ≤ B)
    (h : ∀ d ≤ k, normAt p r (layer F d) ≤ B) :
    BoundedJet (table p hp (box M)) k r ((k+1:ℝ)*B) F :=
  stack hr hb (fun d hd => (Update.Ring.moment_iff hp hr _).mpr (h d hd))

theorem lower (h : BoundedJet (table p hp (box M)) k s B F)
    (hd : d ≤ k) (hr : 0 < r) (hs : r ≤ s) :
    BoundedJet (table p hp (box M)) d r B F := by
  have he : BoundedJet (table p hp (box M)) k r B F :=
    (Update.Ring.moment_iff hp hr _).mpr ((normAt_mono p hs _).trans
      ((Update.Ring.moment_iff hp (hr.trans_le hs) _).mp h))
  unfold BoundedJet at he
  refine he.dom fun x => ?_
  rw [abs_of_nonneg (apply_nonneg ..),abs_of_nonneg (apply_nonneg ..)]
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hd))
    (fun _ _ _ => abs_nonneg _)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem coeff_sub (F G : Word A M → Direction) (d : ℕ) :
    layer (F-G) d = layer F d-layer G d := by
  funext x
  simp only [layer,Pi.sub_apply,map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
