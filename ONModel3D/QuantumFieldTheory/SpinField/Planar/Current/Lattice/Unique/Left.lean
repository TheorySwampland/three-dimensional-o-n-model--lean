module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Shift

/-!
# The left cap is small

A function of the right side which is almost orthogonal to the left side
has a small left cap. Three shifts with powers 7/10, 1/5 and 0 of the width
bring the cap to a fixed distance, where the smeared bound applies.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {D : VectorKernel}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {T T' : Set (Point 2)} {κ κ' : ℝ}
    {k k' : Fin 3 → Point 2 → ℝ} {ζ : RealTest}


/-- A power of the width. -/
@[expose] def powered (t : Spacing) (a : ℝ) : Spacing := ⟨t.val ^ a, Real.rpow_pos_of_pos t.property a⟩

/-- The two errors of a shift between powers of the width. -/
theorem power_error {t : Spacing} (ht : t.val ≤ 1) {a b C N G : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hG₀ : 0 ≤ G) (hG : G ≤ N) (ha : 1 / 50 ≤ a) (hab : 8 * a ≤ 5 * b + 23 / 5) :
    N * √t.val * (1 + C * (powered t a).val ^ (-(4 / 5) : ℝ) * √(powered t b).val) +
      C * (powered t a).val ^ 2 * G ≤ (1 + 2 * C) * N * t.val ^ (1 / 25 : ℝ) := by
  have h₀ : 0 < t.val := t.property
  have hle {x : ℝ} (hx : 1 / 25 ≤ x) : t.val ^ x ≤ t.val ^ (1 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h₀ ht hx
  have h₁ : √t.val = t.val ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have h₂ : √t.val * ((powered t a).val ^ (-(4 / 5) : ℝ) * √(powered t b).val) ≤
      t.val ^ (1 / 25 : ℝ) := by
    change √t.val * ((t.val ^ a) ^ (-(4 / 5) : ℝ) * √(t.val ^ b)) ≤ _
    rw [Real.sqrt_eq_rpow (t.val ^ b), h₁, ← Real.rpow_mul h₀.le, ← Real.rpow_mul h₀.le,
      ← Real.rpow_add h₀, ← Real.rpow_add h₀]
    exact hle (by linarith only [hab])
  have h₃ : (powered t a).val ^ 2 ≤ t.val ^ (1 / 25 : ℝ) := by
    change (t.val ^ a) ^ 2 ≤ _
    rw [← Real.rpow_natCast, ← Real.rpow_mul h₀.le]
    exact hle (by push_cast; linarith only [ha])
  have h₄ : √t.val ≤ t.val ^ (1 / 25 : ℝ) := h₁.trans_le (hle (by norm_num))
  have h₅ := mul_le_mul_of_nonneg_left h₄ hN
  have h₆ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hN hC)
  have h₇ : C * (powered t a).val ^ 2 * G ≤ C * t.val ^ (1 / 25 : ℝ) * N :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₃ hC) hG hG₀ (by positivity)
  linarith only [h₅, h₆, h₇]

/-- Near orthogonality to the left side makes the left cap small. -/
theorem exists_left (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hD : Neutral K Δ D v)
    (hζ : HasCompactSupport ⇑ζ) : ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 →
      ∀ G ∈ regionSpace hm {y | -t.val < y 0}, ∀ N : ℝ, ‖G‖ ≤ N →
      (∀ Z ∈ regionSpace hm {y | y 0 < -t.val}, |⟪Z,G⟫| ≤ N * √t.val * (1 + ‖Z‖)) →
      |smeared K hm Δ v t (front ζ t.val) G| ≤ C * N * t.val ^ (1 / 25 : ℝ) := by
  obtain ⟨B, hB, hball⟩ := hζ.isCompact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨C, hC, hshift⟩ := exists_shift (hm := hm) hν hS h ht hD hζ
  obtain ⟨C₀, hC₀, hsm⟩ := exists_small (hm := hm) hν hS h ht hD B
  obtain ⟨C₁, hC₁, hf⟩ := front_density hζ
  let Q := volume.real (strip ζ 1)
  have hQ : 0 ≤ Q := measureReal_nonneg
  let C₂ := C₀ * (C₁ * |(1 : ℝ)|⁻¹) * (√Q + Q)
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨3 * (1 + 2 * C) + (1 + 2 * C₂), by positivity, fun t ht₁ G hG N hN hZ => ?_⟩
  have h₀ : 0 < t.val := t.property
  have hN₀ : 0 ≤ N := (norm_nonneg G).trans hN
  have hη : 0 ≤ N * √t.val := mul_nonneg hN₀ (Real.sqrt_nonneg _)
  have hmono {a b : ℝ} (hab : b ≤ a) : (powered t a).val ≤ (powered t b).val :=
    Real.rpow_le_rpow_of_exponent_ge h₀ ht₁ hab
  have hone : powered t 1 = t := Subtype.ext (Real.rpow_one _)
  have hzero : (powered t 0).val = 1 := Real.rpow_zero _
  have hle {a : ℝ} (ha : a ≤ 1) : t.val ≤ (powered t a).val := by
    have := hmono ha
    rwa [hone] at this
  have hunit {a : ℝ} (ha : 0 ≤ a) : (powered t a).val ≤ 1 := by
    have := hmono ha
    rwa [hzero] at this
  have hsub {a : ℝ} (ha : a ≤ 1) : ∀ Z ∈ regionSpace hm {y | y 0 < -(powered t a).val},
      |⟪Z,G⟫| ≤ N * √t.val * (1 + ‖Z‖) := fun Z hZ' => hZ Z (regionSpace_mono hm (fun y hy => by
    have h₁ : y 0 < -(powered t a).val := hy
    change y 0 < -t.val
    linarith only [h₁, hle ha]) hZ')
  have hstep {a b : ℝ} (hb₀ : 0 ≤ b) (hba : b ≤ a) (ha : 1 / 50 ≤ a) (ha₁ : a ≤ 1)
      (hab : 8 * a ≤ 5 * b + 23 / 5) :
      |smeared K hm Δ v t (front ζ (powered t a).val) G -
        smeared K hm Δ v t (front ζ (powered t b).val) G| ≤
        (1 + 2 * C) * N * t.val ^ (1 / 25 : ℝ) :=
    (hshift (powered t a) (powered t b) t t.val (hle ha₁) (hle ha₁) (hmono hba) (hunit hb₀) G hG _ hη
      (hsub ha₁)).trans (power_error ht₁ hC.le hN₀ (norm_nonneg G) hN ha hab)
  have h₁ := hstep (a := 1) (b := 7 / 10) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num)
  have h₂ := hstep (a := 7 / 10) (b := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h₃ := hstep (a := 1 / 5) (b := 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [hone] at h₁
  rw [hzero] at h₃
  let V : Set (Point 2) := {y | -t.val < y 0}
  have hV : IsOpen V := half_open (-t.val)
  have hx₀ {x : Point 2} (hx : x ∈ strip ζ 1) : x 0 ≤ -2 := by
    have := strip_left one_pos hx
    rwa [mul_one] at this
  have hc {r : Spacing} (hr : r.val ≤ 1) : strip ζ 1 ⊆ clear V r := fun x hx =>
    half_clear (by linarith only [hx₀ hx, hr, ht₁])
  have h₄ := hsm (powered t (1 / 5)) (hunit (by norm_num)) (strip ζ 1) _ (front ζ 1)
    (Set.inter_subset_left.trans hball) (hf 1) V hV (hc (hunit (by norm_num))) G hG _ hη
    fun Z hZ' => hZ Z (regionSpace_mono hm (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
      have h₅ := (le_abs_self _).trans (coordinate_le (y - x) 0)
      have h₆ : radius (y - x) < (powered t (1 / 5)).val := hxy
      have h₇ : (powered t (1 / 5)).val ≤ 1 := hunit (by norm_num)
      rw [Pi.sub_apply] at h₅
      change y 0 < -t.val
      linarith only [h₅, h₆, h₇, hx₀ hx, ht₁]) hZ')
  rw [smeared_radius hν hS h hD hV hG (hf 1) (hc (hunit (by norm_num))) (hc ht₁)] at h₄
  have h₅ : |smeared K hm Δ v t (front ζ 1) G| ≤ (1 + 2 * C₂) * N * t.val ^ (1 / 25 : ℝ) := by
    refine h₄.trans (le_trans (add_le_add ?_ ?_)
      (power_error (a := 1 / 5) (b := 0) ht₁ hC₂ hN₀ (norm_nonneg G) hN (by norm_num) (by norm_num)))
    · refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hη
      rw [hzero, Real.sqrt_one, mul_one, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (powered t (1 / 5)).property.le _)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ) (by positivity)
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg G)
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg Q)) (by positivity)
  rw [abs_le] at h₁ h₂ h₃ h₅ ⊢
  constructor
  · linarith only [h₁.1, h₂.1, h₃.1, h₅.1]
  · linarith only [h₁.2, h₂.2, h₃.2, h₅.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
