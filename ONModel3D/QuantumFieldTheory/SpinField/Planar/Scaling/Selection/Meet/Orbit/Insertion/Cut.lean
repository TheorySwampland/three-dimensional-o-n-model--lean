module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Touch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For a movable finite window the moment bound costs its volume.
Linearly increasing radial cuts absorb that volume with three
additional powers of the slice radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ}

open Restart.Layer StatisticalMechanics
open Reading.Orbit renaming weight → stageWeight
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)

variable {K : Channel (width m) A} (hk : K.push q = q) (hh : Homogeneous q)
    (f : regular hk) {V : ℕ → Finset Site} {r s : ℕ → ℕ} {D : ℕ}

private theorem window {U : Finset Site} {n m : ℕ}
    (h : U ⊆ box (combine (n+1) m)) :
    (U.card : ℝ) ≤ (8 * ((width m : ℝ)+m+1)^3) * stageWeight 3 n := by
  have h' : U ⊆ move 0 (box (combine (n+1) m)) := by
    intro i hi
    simpa using (mem_move 0 i).mpr (h hi)
  have he : ((combine (n+1) m : ℕ):ℝ) + 1 ≤ ((width m : ℝ) + m + 1) * (n+1) := by
    unfold combine
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) n,mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (Nat.cast_nonneg (α := ℝ) n)]
  refine (card_bound 0 _ h').trans ?_
  unfold stageWeight
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by norm_num)

include hh in
private theorem slice_sum (p : ℕ) (hp : 2 ≤ p) (U : Finset Site) (J : Finset ℕ)
    {n : ℕ} (k : ℕ) (hJ : ∀ j ∈ J, n ≤ D * (j+1)) :
    stageWeight k n * lpNorm (∑ j ∈ J, contribution hk U j f : Hilbert q) p q.toMeasure ≤
      U.card * (((D:ℝ)+1)^k * Moment.size hk k p f.val) := by
  have hl := finite_lp J (fun j => contribution hk U j f) (by omega : 1 ≤ p)
    fun j _ => (contribution_regular hk U j f).2 p
  refine (mul_le_mul_of_nonneg_left hl (zero_le_one.trans (weight_one _ _))).trans ?_
  have hsum := (Moment.total hk k p hp f).summable.sum_le_tsum J
    (fun j _ => Moment.price_nonneg _ _ _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ ((D:ℝ)+1)^k)) (Nat.cast_nonneg U.card))
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hb := finite_lp U (fun i => atom hk j i f.val) (by omega : 1 ≤ p)
    fun i _ => atom_moment hk j i f.val p
  simp only [atom_norm hk hh,sum_const,nsmul_eq_mul] at hb
  refine (mul_le_mul_of_nonneg_left hb (zero_le_one.trans (weight_one k n))).trans ?_
  unfold Moment.price
  rw [mul_left_comm,← mul_assoc (((D:ℝ)+1)^k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (compare_weight k (hJ j hj)) lpNorm_nonneg) (Nat.cast_nonneg _)

include hh in
theorem sumAt_moderate (hV : ∀ᶠ n in atTop, V n ⊆ box (combine (n+1) m)) :
    Moderate (fun n => sumAt hk (V n) (r n) f) := by
  intro p hp
  let B := 8 * ((width m : ℝ)+m+1)^3
  refine ⟨3,B * Moment.size hk 0 p f.val,
    mul_nonneg (by unfold B; positivity) (Moment.size_nonneg ..),?_⟩
  filter_upwards [hV] with n hn
  have ht := slice_sum hk hh f p hp (V n) (range (r n+1)) (D := 0) (n := 0) 0
    (fun _ _ => Nat.zero_le _)
  simp only [stageWeight,pow_zero,one_mul] at ht
  refine ht.trans ?_
  rw [mul_right_comm B]
  exact mul_le_mul_of_nonneg_right (window hn) (Moment.size_nonneg ..)

include hh in
theorem sumAt_close (hV : ∀ᶠ n in atTop, V n ⊆ box (combine (n+1) m))
    (hrs : ∀ᶠ n in atTop, r n ≤ s n) (hr : ∀ᶠ n in atTop, n ≤ D*(r n+1)) :
    Close (fun n => sumAt hk (V n) (s n) f) (fun n => sumAt hk (V n) (r n) f) := by
  let B := 8 * ((width m : ℝ)+m+1)^3
  refine small_of_bounds fun p hp k =>
    ⟨B * (((D:ℝ)+1)^(k+3) * Moment.size hk (k+3) p f.val),?_⟩
  filter_upwards [hV,hrs,hr] with n hn hs hn'
  let J := range (s n+1) \ range (r n+1)
  have hJ (j) (hj : j ∈ J) : n ≤ D*(j+1) :=
    hn'.trans (Nat.mul_le_mul_left D (by
      have := mt mem_range.mpr (mem_sdiff.mp hj).2
      omega))
  have he : ((sumAt hk (V n) (s n) f) - (sumAt hk (V n) (r n) f)).val =
      ∑ j ∈ J, contribution hk (V n) j f :=
    (sum_sdiff_eq_sub (range_mono (Nat.add_le_add_right hs 1))).symm
  rw [Pi.sub_apply,moment,he]
  have hw : 0 < stageWeight 3 n := zero_lt_one.trans_le (weight_one ..)
  apply le_of_mul_le_mul_left _ hw
  rw [← mul_assoc,show stageWeight 3 n * stageWeight k n = stageWeight (k+3) n from
    by rw [mul_comm]; exact (pow_add _ k 3).symm]
  refine (slice_sum hk hh f p hp _ _ _ hJ).trans ?_
  rw [← mul_assoc (stageWeight 3 n) B,mul_comm (stageWeight 3 n)]
  exact mul_le_mul_of_nonneg_right (window hn) (mul_nonneg (by positivity) (Moment.size_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
