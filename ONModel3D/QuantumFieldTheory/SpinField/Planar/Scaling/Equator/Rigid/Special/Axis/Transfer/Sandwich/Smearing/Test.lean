module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Smearing
import Mathlib.MeasureTheory.Integral.Pi

/-! Tensor tests stay smooth and compact after separating time from the spatial plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical (RealTest)
open Critical.Rotation (Plane)
open MeasureTheory QFTInfra.Foundation
open Probe (points points_time)
open scoped ContDiff

private theorem event_test_compact {χ : ℝ → ℝ} {ψ : Plane → ℝ}
    (hχ : HasCompactSupport χ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun p : ℝ × Plane => χ p.1 * ψ p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (hχ.prod hψ) fun p hp => ?_
  change χ p.1 * ψ p.2 ≠ 0 at hp
  exact ⟨subset_tsupport χ (left_ne_zero_of_mul hp),subset_tsupport ψ (right_ne_zero_of_mul hp)⟩

/-- Separate the time factor and the plane factor of one Schwartz test. -/
def separatedTest {χ : ℝ → ℝ} {ψ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχc : HasCompactSupport χ) (hψc : HasCompactSupport ψ) : RealTest :=
  Reading.test ((hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd)) (event_test_compact hχc hψc)

theorem separatedTest_apply {χ : ℝ → ℝ} {ψ : Plane → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχc : HasCompactSupport χ) (hψc : HasCompactSupport ψ) (p : Point 2) :
    separatedTest hχ hψ hχc hψc p = χ (p 0) * ψ (Reading.event p).2 := by
  rw [separatedTest,Reading.test_apply]
  rfl

theorem separatedTest_compact {χ : ℝ → ℝ} {ψ : Plane → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχc : HasCompactSupport χ) (hψc : HasCompactSupport ψ) :
    HasCompactSupport ⇑(separatedTest hχ hψ hχc hψc) := by
  rw [show ⇑(separatedTest hχ hψ hχc hψc) =
    (fun p : ℝ × Plane => χ p.1 * ψ p.2) ∘ Reading.event.toHomeomorph from
    funext (separatedTest_apply hχ hψ hχc hψc)]
  exact (event_test_compact hχc hψc).comp_homeomorph Reading.event.toHomeomorph

variable {k : ℕ}

private theorem product_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin k → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    ContDiff ℝ ∞ (fun x : Fin k → E => ∏ i, f i (x i)) ∧
      HasCompactSupport (fun x : Fin k → E => ∏ i, f i (x i)) := by
  have hK : IsCompact {x : Fin k → E | ∀ i, x i ∈ tsupport (f i)} :=
    isCompact_pi_infinite (fun i => (hc i).isCompact)
  refine ⟨contDiff_prod (fun i _ => (hf i).comp (contDiff_apply ℝ _ i)),
    HasCompactSupport.of_support_subset_isCompact hK fun x hx i => ?_⟩
  exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))

theorem separated_time_test {χ : Fin k → ℝ → ℝ} (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) :
    ContDiff ℝ ∞ (fun u : Fin k → ℝ => ∏ i, χ i (u i)) ∧
      HasCompactSupport (fun u : Fin k → ℝ => ∏ i, χ i (u i)) :=
  product_test hχ hχc

theorem separated_plane_test {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hψc : ∀ i, HasCompactSupport (ψ i)) (hm : ∀ i, (∫ y, ψ i y) = 1) :
    ContDiff ℝ ∞ (fun y : Fin k → Plane => ∏ i, ψ i (y i)) ∧
      HasCompactSupport (fun y : Fin k → Plane => ∏ i, ψ i (y i)) ∧
      (∫ y : Fin k → Plane, ∏ i, ψ i (y i)) = 1 := by
  obtain ⟨hs,hc⟩ := product_test hψ hψc
  refine ⟨hs,hc,?_⟩
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [hm,Finset.prod_const_one]

theorem separated_smear_data {χ : Fin k → ℝ → ℝ} {ψ : Fin k → Plane → ℝ}
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (hψc : ∀ i, HasCompactSupport (ψ i)) :
    let f i := separatedTest (hχ i) (hψ i) (hχc i) (hψc i)
    let g (X : Config 2 k) := ∏ i, f i (X i)
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ u y, g (points u y) = (∏ i, χ i (u i)) * (∏ i, ψ i (y i)) := by
  dsimp only
  obtain ⟨hs,hc⟩ := product_test (fun i => (separatedTest (hχ i) (hψ i) (hχc i) (hψc i)).smooth ⊤)
    (fun i => separatedTest_compact (hχ i) (hψ i) (hχc i) (hψc i))
  refine ⟨hs,hc,fun u y => ?_⟩
  have hplane (i : Fin k) : (Reading.event (points u y i)).2 = y i := by
    rw [points,Reading.event.apply_symm_apply]
  simp only [separatedTest_apply,points_time,hplane,Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
