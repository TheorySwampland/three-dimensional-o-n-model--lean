module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Bridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The frame already pays for the compensated weight of each individual
bridge term. Applying this price before adding the endpoint pairs keeps
the bound independent of the number of marked spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset Network Network.Flow
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Mark.Group (pattern)
open Mark.Orbit (polarity)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ}
open Joint.Density (bridgeMatrix)

def scaled {J : Type} [CommRing J] [Algebra ℝ J] (F : Frame κ) (Y : Flow.Family → J)
    (n : ℕ) : Matrix κ κ J :=
  (F.ratio.val^3)^n • bridgeMatrix F Y n

def total (F : Frame κ) : ℝ :=
  Fintype.card (Fin F.ends.count × Fin F.ends.count) * F.bound

theorem total_nonneg (F : Frame κ) : 0 ≤ total F :=
  mul_nonneg (Nat.cast_nonneg _) F.bound_nonneg

theorem price_rung (F : Frame κ) (n : ℕ) : (F.ratio.val^3)^n ≤ F.rung n := by
  cases n with
  | zero => rw [pow_zero,Frame.rung]
  | succ n =>
    rw [Frame.rung,pow_mul]
    exact le_mul_of_one_le_left (pow_nonneg (pow_nonneg F.ratio.property.le _) _)
      (one_le_pow₀ (by norm_num))

theorem scaled_bound {N : Tuning κ} (hp : F.Paid N F.bound)
    {Y : Flow.Family → ℝ} {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ i j, |Y (F.bridge i j n)| ≤ F.fee (F.bridge i j n) * E) (a c : κ) :
    |scaled F Y n a c| ≤ total F * E := by
  rw [scaled,Matrix.smul_apply,bridgeMatrix,Matrix.of_apply,smul_eq_mul,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (F.bound * E) ?_).trans_eq ?_)
  · rintro ⟨i,j⟩ _
    let m := F.ends.left a i * F.ends.right c j
    have hu : |(F.ratio.val^3)^n * m| ≤ |F.rung n * m| := by
      have hx := pow_nonneg (pow_nonneg F.ratio.property.le 3) n
      rw [abs_mul _ m,abs_mul (F.rung n) m,abs_of_nonneg hx,abs_of_nonneg (hx.trans (price_rung F n))]
      exact mul_le_mul_of_nonneg_right (price_rung F n) (abs_nonneg _)
    rw [smul_eq_mul,← mul_assoc,abs_mul]
    refine (mul_le_mul hu (h i j) (abs_nonneg _) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp.bridge i j a c n) hE
  rw [total,card_univ,nsmul_eq_mul,mul_assoc]

open Eliminate (Label low averaged turnList turnList_averaged)
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}
theorem scaled_error (he : F.ends = b.ends)
    (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d)
    {N : Tuning κ} (hp : F.Paid N F.bound) (g : Group3)
    {Y : Flow.Family → ℝ} {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ i j, |twist g Y (F.bridge i j n) - Y (F.bridge i j n)| ≤
      F.fee (F.bridge i j n) * E) (a u : κ) :
    |(turned (rotation s e g) (scaled F Y n) - scaled F Y n) a u| ≤ total F * E := by
  have ht : turned (rotation s e g) (scaled F Y n) = scaled F (twist g Y) n := by
    rw [scaled,scaled,← bridge_rotate s e he hc hd,turned,turned,Matrix.mul_smul,Matrix.smul_mul]
  have hs : scaled F (twist g Y) n - scaled F Y n =
      scaled F (fun v => twist g Y v - Y v) n := by
    ext i j
    simp only [scaled,Matrix.sub_apply,Matrix.smul_apply,bridgeMatrix,Matrix.of_apply,
      smul_sub,sum_sub_distrib]
  rw [ht,hs]
  exact scaled_bound hp hE h a u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
