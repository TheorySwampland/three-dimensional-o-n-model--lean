module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Parity
import Mathlib.Tactic.Positivity

/-! At a separation scale use the actual finite projection in
the same letter Hilbert space for all polynomial estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Meet.Restart.Layer (slice_hasSum slice_summable shiftMap shiftMap_apply translate_norm)
open Orbit (source)
open Finset MeasureTheory

def partialSum (x : regular v.fixed) (N : ℕ) : regular v.fixed :=
  ∑ n ∈ range (N+1), piece x n

theorem partial_eq (x : regular v.fixed) (N : ℕ) :
    (partialSum v x N).val = (source v.fixed).localize (cubes.box N) x.val := by
  rw [partialSum,Submodule.coe_sum]
  exact (source v.fixed).sum_slice cubes N x.val

theorem partial_local (x : regular v.fixed) (N : ℕ) :
    Localized N (partialSum v x N) := by
  rw [Localized,partial_eq]
  exact (source v.fixed).localize_large (Subset.refl _) _

theorem partial_norm (x : regular v.fixed) (N : ℕ) :
    ‖(partialSum v x N).val‖ ≤ ‖x.val‖ := by
  rw [partial_eq]
  exact (source v.fixed).localize_norm _ x.val

theorem isometry (u : Site) (x : regular v.fixed) :
    ‖(shiftMap v.fixed v.homogeneous u x).val‖ = ‖x.val‖ := by
  rw [shiftMap_apply]
  simpa only [← toReal_eLpNorm,Nat.cast_ofNat,Lp.norm_def] using
    translate_norm v.homogeneous u x.val 2

def price (x : regular v.fixed) (k : ℕ) :=
  ∑' n, Orbit.weight k n * ‖(piece x n).val‖

theorem price_nonneg (x : regular v.fixed) (k : ℕ) : 0 ≤ price v x k :=
  tsum_nonneg fun _ => mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _)

theorem tail (x : regular v.fixed) (N k : ℕ) :
    ‖x.val - (partialSum v x N).val‖ ≤ price v x k / ((N:ℝ)+1)^k := by
  let a n := (piece x n).val
  let c n := Orbit.weight k n * ‖a n‖
  have hn (n) : 0 ≤ c n :=
    mul_nonneg (zero_le_one.trans (Orbit.weight_one ..)) (norm_nonneg _)
  have hc : Summable c := slice_summable v.fixed x k
  have hx : HasSum a x.val := slice_hasSum v.fixed x
  have hb : x.val - (partialSum v x N).val = ∑' j, a (j+(N+1)) := by
    rw [partialSum,Submodule.coe_sum,← hx.tsum_eq,← hx.summable.sum_add_tsum_nat_add (N+1)]
    exact add_sub_cancel_left _ _
  have he := (summable_nat_add_iff (N+1)).mpr hc
  have hf := (summable_nat_add_iff (N+1)).mpr hx.summable
  rw [hb]
  apply (le_div_iff₀ (by positivity : 0 < ((N:ℝ)+1)^k)).mpr
  rw [mul_comm,← norm_smul_of_nonneg (by positivity : 0 ≤ ((N:ℝ)+1)^k)]
  refine le_trans ((hf.hasSum.const_smul (((N:ℝ)+1)^k)).norm_le_of_bounded he.hasSum ?_) ?_
  · intro j
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ ((N:ℝ)+1)^k)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold Orbit.weight
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (by omega : N ≤ j + (N + 1))) 1) _
  change _ ≤ ∑' i, c i
  rw [← hc.sum_add_tsum_nat_add (N+1)]
  exact le_add_of_nonneg_left (sum_nonneg fun n _ => hn n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
