module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The ordinary finite-box increments lie in the common regular
space. Their costs, including those of any controlled observation,
are summable with any extra polynomial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory Finset
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open Meet.Reading.Orbit renaming weight → layerWeight
open LocalTest (regular)
open Meet.Restart.Layer (supported_layer supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {n p : ℕ} {x : regular hk}

theorem Localized.size_le (hx : Localized n x) (k : ℕ) (hp : 2 ≤ p) :
    size hk k p x.val ≤ 2 * (layerWeight (k+1) n * lpNorm x.val p q.toMeasure) := by
  unfold size
  rw [tsum_eq_sum (s := range (n+1)) (fun i hi => ?_)]
  · have hbound (i) (hi : i ∈ range (n+1)) :
        price hk k p x.val i ≤ layerWeight k n * (2 * lpNorm x.val p q.toMeasure) := by
      have hw : layerWeight k i ≤ layerWeight k n :=
        pow_le_pow_left₀ (by positivity) (by
          have h : i ≤ n := mem_range_succ_iff.mp hi
          exact_mod_cast Nat.succ_le_succ h) _
      exact mul_le_mul hw (slice_moment hk i (LocalTest.regular_moment x p) (by omega)).2
        lpNorm_nonneg (zero_le_one.trans (weight_one ..))
    refine (sum_le_sum hbound).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    unfold layerWeight
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hj : n < i := by simpa only [mem_range_succ_iff,not_le] using hi
  rw [price,supported_layer hk hx hj,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),
    eLpNorm_zero,ENNReal.toReal_zero,mul_zero]

theorem localized_slice (x : regular hk) (n : ℕ) :
    (source hk).localize (cubes.box n) ((source hk).slice cubes n x.val) =
      (source hk).slice cubes n x.val := by
  obtain ⟨a,ha⟩ := (source hk).slice_expand cubes n x.val
  rw [ha]
  exact (source hk).localize_expand (Subset.refl _) a

def piece (x : regular hk) (n : ℕ) : regular hk :=
  ⟨_,supported_regular hk (localized_slice x n)⟩

theorem piece_local (x : regular hk) (n : ℕ) : Localized n (piece x n) := localized_slice x n

theorem weighted_piece (x : regular hk) (a k p : ℕ) (hp : 2 ≤ p) :
    Summable (fun n => layerWeight a n * size hk k p (piece x n).val) := by
  refine Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) (size_nonneg ..)) ?_
    ((series hk x (a+(k+1)) p hp).mul_left 2)
  intro n
  refine (mul_le_mul_of_nonneg_left ((piece_local x n).size_le k hp)
    (zero_le_one.trans (weight_one a n))).trans_eq ?_
  unfold piece layerWeight
  rw [pow_add]
  ring

theorem piece_absolute (x : regular hk) : Absolute (piece x) := by
  intro k p hp
  simpa only [layerWeight,pow_zero,one_mul] using weighted_piece x 0 k p hp

theorem piece_sum (x : regular hk) : (piece_absolute x).total = x :=
  Subtype.ext ((piece_absolute x).sum.unique (Meet.Restart.Layer.slice_hasSum hk x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
