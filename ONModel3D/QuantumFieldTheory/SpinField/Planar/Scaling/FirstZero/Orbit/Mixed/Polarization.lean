module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Average

/-! The tolerance needed for repeated readings depends only on the
order and the target value. Each subset of labels gives another unit
bump in the same ball, with an arbitrary bump for the empty subset. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision MeasureTheory QFTInfra.Foundation
open Collision.Split.Polarization (scale_repeat normalized moment_expand reindex)
open Collision.Split.Polarization renaming coefficient → polarCoeff
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open List (replicate)

variable {k : ℕ} {x y : Point 2} {δ : ℝ}

private theorem mean_bump {f : Fin k → RealTest} (hk : 0 < k)
    (hf : ∀ i, IsUnitBumpAt (f i) x δ) : IsUnitBumpAt (meanWindow f) x δ := by
  constructor
  · intro u
    simp only [meanWindow, smul_apply, smul_eq_mul, sum_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hf i).nonneg _)
  · simp only [meanWindow, smul_apply, smul_eq_mul, sum_apply, integral_const_mul]
    rw [integral_finsetSum _ (fun i _ => (f i).integrable)]
    simp only [fun i => (hf i).mass, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')
  · intro u hu
    change meanWindow f u ≠ 0 at hu
    rw [meanWindow, smul_apply, smul_eq_mul, sum_apply] at hu
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
    exact (hf i).support hi

private theorem subset_bump {f : Fin k → RealTest} (hδ : 0 < δ)
    (hf : ∀ i, IsUnitBumpAt (f i) x δ) (s : Finset (Fin k)) :
    ∃ F : RealTest, IsUnitBumpAt F x δ ∧ (∑ i ∈ s, f i) = (s.card : ℝ) • F := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨_, isUnitBumpAt_unitBumpTest x δ hδ, by simp⟩
  let g := fun i : Fin s.card => f (s.equivFin.symm i).val
  have hp := Finset.card_pos.mpr hs
  refine ⟨meanWindow g, mean_bump hp (fun i => hf _), ?_⟩
  rw [← reindex s f, meanWindow, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hp.ne')]

private noncomputable def combine (k : ℕ) (r : Finset (Fin k) → Finset (Fin k) → ℝ) : ℂ :=
  ∑ s : Finset (Fin k), ∑ t : Finset (Fin k),
    polarCoeff s * (sᶜ.card : ℂ)^k * starRingEnd ℂ (polarCoeff t * (tᶜ.card : ℂ)^k) *
      (r s t : ℂ)

private theorem combine_const (k : ℕ) (b : ℝ) : combine k (fun _ _ => b) = b := by
  simp only [combine, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, normalized, map_one, one_mul]

private theorem continuous_combine (k : ℕ) : Continuous (combine k) :=
  continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply t).comp
      (continuous_apply s)))

private theorem mixed_representation {μ : FieldLaw 2} (hm : RegularLaw μ) (hδ : 0 < δ)
    {f g : Fin k → RealTest} (hf : ∀ i, IsUnitBumpAt (f i) x δ)
    (hg : ∀ i, IsUnitBumpAt (g i) y δ) :
    ∃ F G : Finset (Fin k) → RealTest, (∀ s, IsUnitBumpAt (F s) x δ) ∧
      (∀ t, IsUnitBumpAt (G t) y δ) ∧ moment μ (List.ofFn f) (List.ofFn g) =
        combine k (fun s t => repeated μ k (F s) (G t)) := by
  choose F hF he using fun s : Finset (Fin k) => subset_bump hδ hf sᶜ
  choose G hG hd using fun t : Finset (Fin k) => subset_bump hδ hg tᶜ
  refine ⟨F,G,hF,hG,?_⟩
  rw [moment_expand hm.products, combine]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hr : moment μ (replicate k (F s)) (replicate k (G t)) =
      (repeated μ k (F s) (G t) : ℂ) := by
    simpa only [table, List.map_replicate, repeated] using
      hm.stable.symmetric.real (replicate k ⟨F s,(hF s).hasCompactSupport,(hF s).nonneg⟩)
        (replicate k ⟨G t,(hG t).hasCompactSupport,(hG t).nonneg⟩)
  simp only [he, hd, scale_repeat, hr, Complex.ofReal_natCast, map_mul, map_pow,
    Complex.conj_natCast]
  rw [mul_mul_mul_comm (polarCoeff s) _ (starRingEnd ℂ (polarCoeff t)), ← mul_assoc]

theorem mixed_tolerance (k : ℕ) (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {μ : FieldLaw 2} {x y : Point 2} {δ : ℝ}, RegularLaw μ → 0 < δ →
      (∀ f g, IsUnitBumpAt f x δ → IsUnitBumpAt g y δ → dist (repeated μ k f g) b < η) →
      ∀ f g : Fin k → RealTest, (∀ i, IsUnitBumpAt (f i) x δ) →
        (∀ i, IsUnitBumpAt (g i) y δ) →
        dist (moment μ (List.ofFn f) (List.ofFn g)) (b : ℂ) < ε := by
  obtain ⟨η,hη,hu⟩ := Metric.continuousAt_iff.mp
    ((continuous_combine k).continuousAt (x := fun _ _ => b)) ε he
  refine ⟨η,hη,?_⟩
  intro μ x y δ hm hδ hb f g hf hg
  obtain ⟨F,G,hF,hG,hmix⟩ := mixed_representation hm hδ hf hg
  rw [hmix, ← combine_const k b]
  exact hu ((dist_pi_lt_iff hη).mpr fun s =>
    (dist_pi_lt_iff hη).mpr fun t => hb _ _ (hF s) (hG t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
