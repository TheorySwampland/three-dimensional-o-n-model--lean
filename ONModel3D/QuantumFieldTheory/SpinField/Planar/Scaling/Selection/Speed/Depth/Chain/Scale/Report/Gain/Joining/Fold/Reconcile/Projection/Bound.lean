module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Conjugate
import Mathlib.Tactic.Positivity

/-! Aggregate the estimates on words only after applying their printed
weights. The total price covers all fixed orders simultaneously for
both the bridge and the pairing. -/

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
open Eliminate (Label low averaged turnList turnList_averaged)
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}

open PowerSeries WordJet
open Meet.Graph (Entries)

omit [Fintype κ] in
theorem scaled_coeff (F : Frame κ) (Y : Flow.Family → Direction) (n i : ℕ) :
    (scaled F Y n).map (coeff i) = scaled F (fun v => coeff i (Y v)) n := by
  ext j k
  simp only [scaled,Joint.Density.bridgeMatrix,Matrix.of_apply,Matrix.map_apply,
    Matrix.smul_apply,map_smul,map_sum]

omit [Fintype κ] in
theorem entries_of_coeff {Y : Matrix κ κ Direction} {k : ℕ} {A : ℝ}
    (h : ∀ i ≤ k, ∀ j l, |Y.map (coeff i) j l| ≤ A) :
    Entries (testNorm k 1) Y (((k:ℝ)+1)*A) := by
  intro j l
  rw [testNorm,radius_eq]
  refine (sum_le_card_nsmul _ _ A ?_).trans_eq ?_
  · intro i hi
    rw [abs_one,one_pow,mul_one,realNorm_eq]
    exact h i (mem_range_succ_iff.mp hi) j l
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]

def charge (F : Frame κ) (k : ℕ) (A : ℝ) := ((k:ℝ)+1)*(total F * A)

theorem charged (he : F.ends = b.ends)
    (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d)
    {N : Tuning κ} (hp : F.Paid N F.bound)
    {Y : Flow.Family → Direction} {n k : ℕ} {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : ∀ i j, PerWord F k A E Y (F.bridge i j n)) :
    Entries (testNorm k 1) (scaled F Y n) (charge F k A) ∧
    ∀ a : Group3, Entries (testNorm k 1)
      (conjugate (rotation s e a) (scaled F Y n) - scaled F Y n) (charge F k E) := by
  constructor
  · apply entries_of_coeff
    intro i hi
    rw [scaled_coeff]
    exact scaled_bound hp hA (fun j l => (h j l i hi).1)
  intro a
  apply entries_of_coeff
  intro i hi j l
  have hm : (conjugate (rotation s e a) (scaled F Y n) - scaled F Y n).map (coeff i) =
      turned (rotation s e a) (scaled F (fun v => coeff i (Y v)) n) -
      scaled F (fun v => coeff i (Y v)) n := by
    rw [← scaled_coeff,← coefficient_conjugate]
    ext m r
    simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
  rw [hm]
  exact scaled_error s e he hc hd hp a hE (fun m r => (h m r i hi).2 a) j l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
