module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Stencil
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Packet

/-!
# Predicting a marked pair times a magnetic window

The absolute moment is taken only after resampling the strict interior
of the cube. Summing over the window and the fixed stencil preserves
the normalization at the marked width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open Thermal.Dose (arm arm_nonneg)
open WallGate (Cost)

namespace SmallWindow

variable {C : ℝ}

open ContactGrid (window)
open Shell (endpoint stencilSize stencil_nonneg packet_single)
open Insertion.Radial (Index color)

def markedWindow (z : Spacing → Spacing) (a : Spacing) (R : ℕ+)
    (s t : Site) (i j : Fin 2) (Y : Finset Site) (g : Site → ℝ) : Observable :=
  fun σ => (z (inverseWidth R)).val ^ 2 * (σ s).val i * (σ t).val i * window z a j Y g σ

theorem markedWindow_bounded (z : Spacing → Spacing) (a : Spacing) (R : ℕ+)
    (s t : Site) (i j : Fin 2) (Y : Finset Site) (g : Site → ℝ) :
    IsBoundedObservable (markedWindow z a R s t i j Y g) :=
  (((coordinate_bounded s i).smul ((z (inverseWidth R)).val ^ 2)).mul
    (coordinate_bounded t i)).mul (.of_continuous (ContactGrid.window_continuous z a j Y g))

theorem markedWindow_le (z : Spacing → Spacing) (a : Spacing) (R : ℕ+)
    {n : ℕ} {s t : Site} {Y : Finset Site} {g : Site → ℝ}
    (hs : s ∈ box R.val) (ht : t ∈ box R.val) (hsep : 2 * (R.val : ℝ) ≤ ‖s - t‖)
    (i j : Fin 2) (hY : Y ⊆ box (n - R.val)) (hg : ∀ y ∈ Y, |g y| ≤ 1)
    (hn : 2 * R.val ≤ n) :
    prediction (markedWindow z a R s t i j Y g) n ≤
      (z (inverseWidth R)).val ^ 2 * (a.val ^ 3 * (z a).val) *
        (armCost (R.val / 2) * (closeSum R s Y + closeSum R t Y)) := by
  let Z := (z (inverseWidth R)).val
  let Q := Z ^ 2 * (a.val ^ 3 * (z a).val)
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le)
  let X (y : Site) : Observable := fun τ => (τ s).val i * (τ t).val i * (τ y).val j
  let F (y : Site) := (Q * g y) • X y
  have hb (y) : IsBoundedObservable (F y) :=
    (((coordinate_bounded s i).mul (coordinate_bounded t i)).mul (coordinate_bounded y j)).smul _
  have he : markedWindow z a R s t i j Y g = ∑ y ∈ Y, F y := by
    funext σ
    simp only [markedWindow, window, Finset.mul_sum, F, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Q, Z, X]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hp : R.val ≤ n - R.val := by omega
  have hz : n - R.val + R.val ≤ n := by omega
  rw [he, closeSum, closeSum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (prediction_finsetSum_le n F hb Y).trans (Finset.sum_le_sum fun y hy => ?_)
  have hr := prediction_triple (Cut.box_subset hp hs) (Cut.box_subset hp ht)
    (hY hy) hz hsep i j
  rw [show F y = (Q * g y) • X y from rfl, prediction_smul, abs_mul, abs_of_nonneg hQ]
  exact mul_le_mul (mul_le_of_le_one_right hQ (hg y hy)) hr (prediction_nonneg _ _) hQ

theorem endpoint_distance (R : ℕ+) (j : Index) :
    2 * (R.val : ℝ) ≤ ‖endpoint R j - -endpoint R j‖ := by
  let k := (axes j.1).1
  have hne : (axes j.1).1 ≠ (axes j.1).2 :=
    (show ∀ j : Fin 3, (axes j).1 ≠ (axes j).2 by decide) _
  have he : endpoint R j k = (R.val : ℤ) := by simp [endpoint, offset, k, hne]
  have h := norm_le_pi_norm (endpoint R j - -endpoint R j) k
  rw [Pi.sub_apply, Pi.neg_apply, he, Int.norm_eq_abs, Int.cast_sub, Int.cast_neg,
    Int.cast_natCast, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)] at h
  exact h

/-- The scalar and polarization of the six-pair observation are arbitrary.
The constant is independent of both, as well as of the integer width. -/
theorem template_window_prediction_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    {d : ℝ} (hd : Δ < d) (hd' : d < 1) (L : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, ∀ n : ℕ,
      ∀ j : Fin 2, ∀ Y ⊆ box (L * R.val), ∀ g : Site → ℝ,
      (∀ y ∈ Y, |g y| ≤ 1) → a.val * (R.val : ℝ) ≤ 1 → 2 * R.val ≤ n →
      Y ⊆ box (n - R.val) →
      ∀ (δ b : ℝ) (A : Tensor), (R.val : ℝ) ^ 3 *
        prediction (template δ b z R A * window z a j Y g) n ≤
        stencilSize δ b A * (J * (a.val * (R.val : ℝ)) ^ (3 - d)) := by
  obtain ⟨J, hJ, hj⟩ := conditional_cost_bound hν hS h hC hc hd hd' L
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hj] with a ha R n j Y hY g hg hr hn hY' δ b A
  let w := Insertion.Radial.coefficient δ b (Real.sqrt 2) A
  let F (i : Index) := w i • markedWindow z a R (endpoint R i) (-endpoint R i) (color i) j Y g
  have he : (-(R.val : ℝ) ^ 3) • (template δ b z R A * window z a j Y g) = ∑ i, F i := by
    funext σ
    rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, ← mul_assoc, packet_single, Finset.sum_mul,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have hb (i : Index) : IsBoundedObservable (F i) := (markedWindow_bounded ..).smul _
  have ht : (R.val : ℝ) ^ 3 * prediction (template δ b z R A * window z a j Y g) n =
      prediction (∑ i, F i) n := by
    rw [← he, prediction_smul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (R.val : ℝ) ^ 3)]
  rw [ht, stencilSize, Finset.sum_mul]
  refine (prediction_finsetSum_le n F hb _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : endpoint R i ∈ box R.val := offset_mem_box _ _ _
  have ht' : -endpoint R i ∈ box R.val := neg_offset_mem_box _ _ _
  unfold F
  rw [prediction_smul]
  exact mul_le_mul_of_nonneg_left
    ((markedWindow_le z a R hs ht' (endpoint_distance R i) (color i) j hY' hg hn).trans
      (ha R _ hs _ ht' Y hY hr)) (abs_nonneg _)

/-- A single radius condition suffices if the support is specified only
by a multiple of the marked width. -/
theorem template_window_prediction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    {d : ℝ} (hd : Δ < d) (hd' : d < 1) (L : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, ∀ n : ℕ,
      ∀ j : Fin 2, ∀ Y ⊆ box (L * R.val), ∀ g : Site → ℝ,
      (∀ y ∈ Y, |g y| ≤ 1) → a.val * (R.val : ℝ) ≤ 1 → (L + 2) * R.val ≤ n →
      ∀ (δ b : ℝ) (A : Tensor), (R.val : ℝ) ^ 3 *
        prediction (template δ b z R A * window z a j Y g) n ≤
        stencilSize δ b A * (J * (a.val * (R.val : ℝ)) ^ (3 - d)) := by
  obtain ⟨J, hJ, hj⟩ := template_window_prediction_local hν hS h hC hc hd hd' L
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hj] with a ha R n j Y hY g hg hr hn
  rw [Nat.add_mul] at hn
  exact ha R n j Y hY g hg hr (by omega) (hY.trans (Cut.box_subset (by omega)))

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
