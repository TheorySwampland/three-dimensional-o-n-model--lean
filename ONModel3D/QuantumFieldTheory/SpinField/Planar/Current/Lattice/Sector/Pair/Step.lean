module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pair.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Difference
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Differences in the position of one bond

A difference of order k of a bond fades with the power 2 + k. It is an
alternating sum of translates, and its pairing with a word converges to the
difference of the functional.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift)
open Critical.Interaction hiding radius
open Scaling
open Mesh.Grid (centered)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement (inBox_bounded)
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η g C₀ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- Iterated differences are alternating sums of translates. -/
theorem step_sum (u : Site) (X : Observable) (k : ℕ) (v : Site) :
    shift v ((step u)^[k] X) = ∑ t ∈ Finset.range (k + 1),
      ((-1 : ℝ) ^ k * ((-1) ^ t * k.choose t)) • shift (v + t • u) X := by
  funext σ
  have h : ∀ (k : ℕ) (v : Site), shift v ((step u)^[k] X) σ =
      (fwdDiff u)^[k] (fun v => shift v X σ) v := by
    intro k
    induction k with
    | zero =>
      intro v
      rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_shift, fwdDiff,
        Pi.sub_apply, ih, ih]
  rw [h, fwdDiff_iter_eq_sum_shift, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hs : (-1 : ℝ) ^ (k - t) = (-1) ^ k * (-1) ^ t := by
    rw [← pow_add, show k + t = (k - t) + 2 * t by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
  push_cast
  rw [hs]
  ring

/-- The difference of order k of one bond along the cell of q. -/
theorem bond_step_fades (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (hp : BoundedPrediction) (z : Spacing → Spacing) (k : ℕ) :
    ∃ D c : ℝ, 0 < D ∧ 1 ≤ c ∧ ∀ (i : Fin 3) (q : Point 2),
      Fades r (2 + k) (D * max 1 ‖q‖ ^ k) (c * max 1 ‖q‖) fun j =>
        (step (cell (mesh (r j)) q))^[k] (slot z (r j) (.inr i)) := by
  obtain ⟨D, hD, hd⟩ := bond_profile ht hp
  obtain ⟨C, hC, c, _, hs⟩ := step_prediction hν ht k (zero_le_two (α := ℝ))
  refine ⟨C * 2 ^ k * D, 2 * (c + k + 16), by positivity, ?_, fun i q => ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) k]
  filter_upwards [he.radii.eventually_ge_atTop 16] with j hj
  let H := max 1 ‖q‖
  have hH : 1 ≤ H := le_max_left _ _
  have hj₁ : (16 : ℝ) ≤ r j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < r j := by linarith
  have hrH : (r j : ℝ) ≤ r j * H := le_mul_of_one_le_right hj₀.le hH
  let l := ⌈(r j : ℝ) * H⌉₊ + 1
  have hl₁ : (r j : ℝ) * H + 1 ≤ l := by
    unfold l
    push_cast
    linarith [Nat.le_ceil ((r j : ℝ) * H)]
  have hl₂ : (l : ℝ) ≤ 2 * (r j * H) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (r j : ℝ) * H)
    unfold l
    push_cast
    linarith
  have hu : cell (mesh (r j)) q ∈ box l := by
    refine box_real.mpr ((cell_norm (by omega) q).trans (le_trans ?_ hl₁))
    linarith [mul_le_mul_of_nonneg_left (le_max_right 1 ‖q‖) hj₀.le]
  have hM : ((max 16 l : ℕ) : ℝ) ≤ 2 * (r j * H) := by
    rw [Nat.cast_max]
    exact max_le (by push_cast; linarith) hl₂
  refine ⟨step_bounded (slot_bounded z (r j) _) _ k, fun n hn => ?_⟩
  have hn' : 2 * (c + k + 16) * (r j * H) ≤ (n : ℝ) := by
    refine le_trans (le_of_eq ?_) hn
    ring
  have hrH₀ : 0 ≤ (r j : ℝ) * H := by positivity
  have hcH : 0 ≤ (c : ℝ) * (r j * H) := by positivity
  have hkH : 0 ≤ (k : ℝ) * (r j * H) := by positivity
  have hn₁ : c * max 16 l ≤ n := by
    have h : (c : ℝ) * ((max 16 l : ℕ) : ℝ) ≤ n := by
      have := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) c)
      linarith
    exact_mod_cast h
  have hn₂ : 2 + k * l ≤ n := by
    have h : (2 : ℝ) + k * l ≤ n := by
      have := mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (α := ℝ) k)
      linarith
    exact_mod_cast h
  have hrn : r j ≤ n := by
    have h : (r j : ℝ) ≤ n := by linarith
    exact_mod_cast h
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨w, hw⟩ := hd z (r j) (by omega) i
  have hbox := inBox_bounded ν (slot_bounded z (r j) (.inr i)) (slot_support z (r j) (.inr i))
  refine ⟨((step_box hν hbox hu k).enlarge hn₂).dependsOn, ?_⟩
  have h₁ := hs (slot z (r j) (.inr i)) 16 l (cell (mesh (r j)) q) w (slot_bounded z (r j) _)
    (dependsOn_box_mono (by norm_num) (slot_support z (r j) _)) (by norm_num) hu hw.rises hw.nonneg
    hw.bound n hn₁
  have hq : 0 < (r j : ℝ) / n := by positivity
  calc
    _ ≤ C * (((max 16 l : ℕ) : ℝ) / n) ^ k * w n := h₁
    _ ≤ C * (2 * (r j * H) / n) ^ k * (D * ((r j : ℝ) / n) ^ (2 : ℝ)) := by
      have h₂ := hw.above n hrn
      have h₃ := hw.nonneg n (by omega)
      gcongr
    _ = _ := by
      rw [Real.rpow_add hq, Real.rpow_natCast, show 2 * (r j * H) / (n : ℝ) = 2 * H * (r j / n) by ring,
        mul_pow, mul_pow]
      ring

/-- A bond at a moved cell and a fixed word. -/
theorem Extremal.step_tends (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (i : Fin 3) (u q : Point 2) (t : ℕ) {w : Functional.Word}
    (hw : Functional.Separated (Functional.bondAt i (u + (t : ℝ) • q) + w)) :
    Tendsto (ratio ν a b r h fun j =>
      shift (cell (mesh (r j)) u + t • cell (mesh (r j)) q) (slot z (r j) (.inr i)) *
        reading z (r j) w) (hyperfilter ℕ)
      (𝓝 (functional ν z a b r h (Functional.bondAt i (u + (t : ℝ) • q) + w))) := by
  obtain ⟨n, l, y, rfl⟩ := exists_letters w
  have hword : Functional.bondAt i (u + (t : ℝ) • q) + Functional.word l y =
      Functional.word (Fin.cons (.inr i) l) (Fin.cons (u + (t : ℝ) • q) y) :=
    (Functional.word_cons _ _ _ _).symm
  rw [hword] at hw ⊢
  let s (j : ℕ) : Fin (n + 1) → Site :=
    Fin.cons (cell (mesh (r j)) u + t • cell (mesh (r j)) q) fun k => cell (mesh (r j)) (y k)
  have hs : ∀ᶠ j in atTop, ∀ k, ‖real (s j k) -
      (r j : ℝ) • (Fin.cons (u + (t : ℝ) • q) y : Config 2 (n + 1)) k‖ ≤ 1 + t := by
    filter_upwards [he.radii.eventually_gt_atTop 0] with j hj
    refine Fin.cases ?_ fun k => ?_
    · change ‖real (cell (mesh (r j)) u + t • cell (mesh (r j)) q) -
        (r j : ℝ) • (u + (t : ℝ) • q)‖ ≤ 1 + t
      have e : real (cell (mesh (r j)) u + t • cell (mesh (r j)) q) -
          (r j : ℝ) • (u + (t : ℝ) • q) = (real (cell (mesh (r j)) u) - (r j : ℝ) • u) +
            (t : ℝ) • (real (cell (mesh (r j)) q) - (r j : ℝ) • q) := by
        funext k
        simp only [real, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
        push_cast
        simp only [Pi.mul_apply, Pi.natCast_apply, Int.cast_mul, Int.cast_natCast]
        ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (cell_close hj u) ?_)
      rw [norm_smul, Real.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg t) (cell_close hj q)
    · exact (cell_close hj (y k)).trans (le_add_of_nonneg_right (Nat.cast_nonneg t))
  have h₁ := he.moves hν hS hl ht hp (Fin.cons (.inr i) l) (Fin.cons (u + (t : ℝ) • q) y)
    ((Functional.word_separated _ _).mp hw) s
    ((positions_tend he.radii hs).mono_left Nat.hyperfilter_le_atTop)
  have hform : (fun j => ∏ k, shift (s j k) (slot z (r j) ((Fin.cons (.inr i) l : Fin (n + 1) → Base) k))) =
      fun j => shift (cell (mesh (r j)) u + t • cell (mesh (r j)) q) (slot z (r j) (.inr i)) *
        reading z (r j) (Functional.word l y) := funext fun j => by
    rw [Fin.prod_univ_succ, reading_letters, letters_apply]
    rfl
  rwa [hform] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
