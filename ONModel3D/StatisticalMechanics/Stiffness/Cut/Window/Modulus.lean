module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeShift

/-! The mean squares of the scaled Ward field are bounded uniformly in the scale.
Reflections at two parallel planes differ by a translation, which moves the test
by the macroscopic distance of the planes, so the mean square of the difference
of the reflected fields is quadratic in this distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Window

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Test Compact jointField sampleNorm)
open Markov (mirror reindex)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale samplePoint)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {w : Test}

/-- The support of a compact test lies in a cube. -/
theorem exists_radius {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ z, f z ≠ 0 → ‖z‖ ≤ ρ := by
  obtain ⟨ρ, hρ⟩ := hf.isCompact.isBounded.exists_norm_le
  exact ⟨max ρ 0, le_max_right _ _, fun z hz =>
    (hρ z (subset_tsupport _ hz)).trans (le_max_left _ _)⟩

/-- A smooth compact test moves by at most a multiple of the translation. -/
theorem exists_shift_bound {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : Point 2, ‖z‖ ≤ 2 → sampleNorm (f - shiftProbe z f) ≤ L * ‖z‖ := by
  obtain ⟨K, hK⟩ := (f.smooth 1).lipschitzWith_of_hasCompactSupport hf one_ne_zero
  obtain ⟨ρ, hρ, hs⟩ := exists_radius hf
  refine ⟨K + (ρ + 2) ^ 4 * K, by positivity, fun z hz => ?_⟩
  have h1 (x : Point 2) : |(f - shiftProbe z f) x| ≤ K * ‖z‖ := by
    have h := hK.dist_le_mul x (x - z)
    rwa [Real.dist_eq, dist_eq_norm, sub_sub_cancel] at h
  refine (Joint.sampleNorm_le h1 (L := (ρ + 2) ^ 4 * (K * ‖z‖)) fun x => ?_).trans_eq (by ring)
  by_cases hx : ‖x‖ ≤ ρ + 2
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 4) (h1 x) (abs_nonneg _) (by positivity)
  · have h2 : f x = 0 := by
      by_contra h
      linarith only [hs x h, hx, not_le.mp hx]
    have h3 : f (x - z) = 0 := by
      by_contra h
      linarith only [hs _ h, not_le.mp hx, norm_sub_norm_le x z, hz]
    have h4 : (f - shiftProbe z f) x = 0 := by
      change f x - f (x - z) = 0
      rw [h2, h3, sub_zero]
    rw [h4, abs_zero, mul_zero]
    positivity

theorem natScale_val {R : ℕ} (hR : 1 ≤ R) : (natScale R).val = R :=
  max_eq_left (by exact_mod_cast hR)

theorem one_le_natScale (R : ℕ) : 1 ≤ (natScale R).val := le_max_right _ _

/-- The mirror images at two planes differ by a translation. -/
theorem mirror_translate (n : ℤ) (σ : SpinConfiguration N) :
    reindex (mirror 0 n) σ = fun z => reindex (mirror 0 0) σ ((Pi.single 0 (-(2*n)) : Site) + z) := by
  funext z
  refine congrArg σ ?_
  change Function.update z 0 (2*n - z 0) = Function.update (Pi.single 0 (-(2*n)) + z) 0
    (2*0 - ((Pi.single 0 (-(2*n)) + z : Site) 0))
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]
    ring
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

theorem norm_samplePoint_single (r : Scale) (t : ℤ) :
    ‖samplePoint r (Pi.single 0 t : Site)‖ = |(t:ℝ)| / r.val := by
  have h : samplePoint r (Pi.single 0 t : Site) = Pi.single 0 ((t:ℝ) / r.val) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [samplePoint]
    · simp [samplePoint, Pi.single_eq_of_ne hi]
  rw [h, Pi.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos r.property]

theorem jointField_energy (hβ : 0 < β) (h : IsPhase β ν) (hT : T.adjoint = -T) (y : SpinSpace N)
    (hc : Compact w) : ∃ C : ℝ, ∀ R : ℕ,
      ∫ σ, jointField β T (magnetization ν) y (natScale R) w σ ^ 2 ∂ν.toMeasure ≤ C := by
  obtain ⟨C, -, H⟩ := Joint.exists_joint_sq_bound hβ h hT y
  exact ⟨_, fun R => H _ (one_le_natScale R) w hc⟩

theorem jointField_modulus (hβ : 0 < β) (h : IsPhase β ν) (hT : T.adjoint = -T) (y : SpinSpace N)
    (hc : Compact w) : ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ n : ℕ, n ≤ R →
      ∫ σ, (jointField β T (magnetization ν) y (natScale R) w (reindex (mirror 0 0) σ) -
        jointField β T (magnetization ν) y (natScale R) w (reindex (mirror 0 n) σ)) ^ 2
          ∂ν.toMeasure ≤ C * ((n + 1) / R) ^ 2 := by
  obtain ⟨C, hC, H⟩ := Joint.exists_joint_sq_bound hβ h hT y
  choose L hL hb using fun a => exists_shift_bound (hc a)
  refine ⟨C * (∑ a, L a ^ 2) * 4, fun R hR n hn => ?_⟩
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  let r := natScale R
  let a : Site := Pi.single 0 (-(2*(n:ℤ)))
  let z := samplePoint r a
  have hz : ‖z‖ = 2 * n / R := by
    refine (norm_samplePoint_single r _).trans ?_
    rw [show r.val = R from natScale_val hR]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hz2 : ‖z‖ ≤ 2 := by
    rw [hz, div_le_iff₀ hR']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) zero_le_two
  let G (σ : SpinConfiguration N) : ℝ :=
    jointField β T (magnetization ν) y r (w - Joint.shift z w) σ ^ 2
  have hG : Continuous G := (Joint.continuous_jointField _ _ _ _).pow 2
  have hp := Markov.mirror_preserving hβ h 0 0
  have h1 := integral_map hp.aemeasurable (f := G) hG.aestronglyMeasurable
  rw [hp.map_eq] at h1
  have h2 (σ : SpinConfiguration N) : jointField β T (magnetization ν) y r w (reindex (mirror 0 0) σ) -
      jointField β T (magnetization ν) y r w (reindex (mirror 0 n) σ) =
        jointField β T (magnetization ν) y r (w - Joint.shift z w) (reindex (mirror 0 0) σ) := by
    rw [mirror_translate n σ, Joint.jointField_translate]
    exact ((Joint.jointLinear β T (magnetization ν) y r (reindex (mirror 0 0) σ)).map_sub w
      (Joint.shift z w)).symm
  have hs : Compact (w - Joint.shift z w) := fun b =>
    (hc b).sub ((hc b).comp_homeomorph (Homeomorph.subRight z))
  calc _ = ∫ σ, G σ ∂ν.toMeasure := by
        rw [h1]
        exact integral_congr_ae (.of_forall fun σ => congrArg (· ^ 2) (h2 σ))
    _ ≤ C * ∑ b, sampleNorm ((w - Joint.shift z w) b) ^ 2 := H r (one_le_natScale R) _ hs
    _ ≤ C * ∑ b, (L b * ‖z‖) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hC
        exact pow_le_pow_left₀ (apply_nonneg _ _) (hb b z hz2) 2
    _ = C * (∑ b, L b ^ 2) * ‖z‖ ^ 2 := by
        simp only [mul_pow, ← Finset.sum_mul, mul_assoc]
    _ ≤ C * (∑ b, L b ^ 2) * (4 * ((n + 1) / R) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        rw [hz, div_pow, div_pow, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith only [this]
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Window
end
