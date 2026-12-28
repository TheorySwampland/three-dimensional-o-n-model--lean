module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Similarity
public import StressTensor.Primary.Slice

/-! The finite face identity fixes the full angular coefficient of a
single magnetic pair. Comparisons are made at a common center and the
same relative aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Fixed (contraction)
open StressTensor.Primary (shear same)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n : ℕ}
    {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n} {x u v e : Point 2} {s : ℝ}

theorem shear_symm (u v : Point 2) : (shear u v).IsSymm := by
  simp [IsSymm, shear, transpose_vecMulVec]

theorem shear_trace (hu : radius u = 1) (hv : radius v = 1) : (shear u v).trace = 0 := by
  rw [shear, trace_sub, trace_vecMulVec, trace_vecMulVec, ← radius_sq, ← radius_sq,
    hu, hv, sub_self]

theorem split_coefficient {M : Tensor} {scalar : ℝ → ℝ}
    (hs : HasPointSplitting G Δ B) (hx : Function.Injective (Fin.cons x y))
    (ha : ∀ u : Point 2, radius u = 1 →
      Tendsto (fun r => (pair G Δ l y x u r - scalar r) / (2 * r) ^ 3) (𝓝[>] 0)
        (𝓝 (contraction (vecMulVec u u) M))) (A : Tensor) (hA : A.IsSymm) (ht : A.trace = 0) :
    G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) = charge Δ B * contraction A M := by
  have ham := (angular_limit ha A 1 (by simp)).const_mul (charge Δ B)
  simp only [Matrix.one_mulVec] at ham
  rw [sample_form A M hA, ht, zero_div, zero_smul, sub_zero] at ham
  refine tendsto_nhds_unique (hs _ _ _ _ hx _ hA) (ham.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (splitStress_eq G Δ B hh A x l y).symm

/-- Angular fusion with the spectators fixed. -/
def AngularOn (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) : Prop :=
  ∀ x, Function.Injective (Fin.cons x y) → AngularAt (pair G Δ l y) x

theorem shear_limit_on (hs : HasPointSplitting G Δ B) (ha : AngularOn G Δ l y)
    (hx : Function.Injective (Fin.cons x y))
    (hu : radius u = 1) (hv : radius v = 1) :
    Tendsto (fun h => charge Δ B *
      ((pair G Δ l y x u h - pair G Δ l y x v h) / (2 * h) ^ 3)) (𝓝[>] 0)
      (𝓝 (G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons x y))) := by
  obtain ⟨scalar, M, hm⟩ := ha x hx
  rw [split_coefficient hs hx hm _ (shear_symm u v) (shear_trace hu hv)]
  have ht := ((hm u hu).sub (hm v hv)).const_mul (charge Δ B)
  simp only [← sub_div, sub_sub_sub_cancel_right] at ht
  have he : contraction (shear u v) M =
      contraction (vecMulVec u u) M - contraction (vecMulVec v v) M := by
    simp only [contraction, shear, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  exact ht

theorem shear_limit (hs : HasPointSplitting G Δ B) (ha : Angular G Δ)
    (l : Fin n → Fin 2 ⊕ Tensor) (hx : Function.Injective (Fin.cons x y))
    (hu : radius u = 1) (hv : radius v = 1) :
    Tendsto (fun h => charge Δ B *
      ((pair G Δ l y x u h - pair G Δ l y x v h) / (2 * h) ^ 3)) (𝓝[>] 0)
      (𝓝 (G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons x y))) :=
  shear_limit_on hs (ha n l y) hx hu hv

/-- The pointwise estimate on one fixed exterior word. -/
def SmallOn (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) : Prop :=
  ∀ x : Point 2,
    Function.Injective (Fin.cons x y) → ∀ u : Point 2, radius u = 1 →
      Tendsto (fun h => (pair G Δ l y x u h - G n l y) / h) (𝓝[>] 0) (𝓝 0)

/-- A value estimate alone, with no derivative or uniformity in the
center or direction. -/
def Small (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n), SmallOn G Δ l y

/-- A center on the ray u, with fixed relative aperture and direction e. -/
def reading (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (u e : Point 2) (s t : ℝ) : ℝ :=
  charge Δ B / 8 * (pair G Δ l y (s • u) e (s * t) - G n l y)

theorem reading_small_on (hm : SmallOn G Δ l y) (hs : 0 < s)
    (hx : Function.Injective (Fin.cons (s • u) y))
    (he : radius e = 1) (B : ℝ) :
    Tendsto (fun t => reading G Δ B l y u e s t / t) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((hm _ hx e he).comp (UniqueCFT.tendsto_pos_mul_zero hs)).const_mul
    (charge Δ B / 8 * s)
  rw [mul_zero] at ht
  apply ht.congr
  intro t
  simp only [Function.comp_apply, reading]
  field_simp

theorem reading_small (hm : Small G Δ) (hs : 0 < s)
    (l : Fin n → Fin 2 ⊕ Tensor) (hx : Function.Injective (Fin.cons (s • u) y))
    (he : radius e = 1) (B : ℝ) :
    Tendsto (fun t => reading G Δ B l y u e s t / t) (𝓝[>] 0) (𝓝 0) :=
  reading_small_on (hm n l y) hs hx he B

theorem reading_same_on (hs : HasPointSplitting G Δ B) (ha : AngularOn G Δ l y)
    (hr : 0 < s)
    (hx : Function.Injective (Fin.cons (s • u) y)) (he : radius e = 1) (hv : radius v = 1) :
    Tendsto (same (reading G Δ B l y u e) (reading G Δ B l y u v) s) (𝓝[>] 0)
      (𝓝 (s ^ 3 * G (n + 1) (Fin.cons (.inr (shear e v)) l) (Fin.cons (s • u) y))) := by
  have ht := ((shear_limit_on hs ha hx he hv).comp (UniqueCFT.tendsto_pos_mul_zero hr)).const_mul
    (s ^ 3)
  apply ht.congr
  intro t
  simp only [Function.comp_apply, same, reading, mul_pow]
  field_simp
  ring

theorem reading_same (hs : HasPointSplitting G Δ B) (ha : Angular G Δ)
    (hr : 0 < s) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective (Fin.cons (s • u) y)) (he : radius e = 1) (hv : radius v = 1) :
    Tendsto (same (reading G Δ B l y u e) (reading G Δ B l y u v) s) (𝓝[>] 0)
      (𝓝 (s ^ 3 * G (n + 1) (Fin.cons (.inr (shear e v)) l) (Fin.cons (s • u) y))) :=
  reading_same_on hs (ha n l y) hr hx he hv

theorem small_on_of_power (hd : 1 / 2 < Δ)
    (hb : ∀ x : Point 2,
      Function.Injective (Fin.cons x y) → ∀ u : Point 2, radius u = 1 →
        ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), |pair G Δ l y x u h - G n l y| ≤ C * h ^ (2 * Δ)) :
    SmallOn G Δ l y := by
  intro x hx u hu
  obtain ⟨C, hC⟩ := hb x hx u hu
  have he : 0 < 2 * Δ - 1 := by linarith
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (h0.rpow_const (p := 2 * Δ - 1) (Or.inr he.le)).const_mul C
  rw [Real.zero_rpow he.ne', mul_zero] at ht
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht)
  filter_upwards [self_mem_nhdsWithin, hC] with h hh hbound
  change 0 < h at hh
  rw [Function.comp_apply, abs_div, abs_of_pos hh, Real.rpow_sub hh, Real.rpow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hbound hh.le

theorem small_of_power (hd : 1 / 2 < Δ)
    (hb : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ u : Point 2, radius u = 1 →
        ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), |pair G Δ l y x u h - G n l y| ≤ C * h ^ (2 * Δ)) :
    Small G Δ := by
  exact fun n l y => small_on_of_power hd (hb n l y)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
