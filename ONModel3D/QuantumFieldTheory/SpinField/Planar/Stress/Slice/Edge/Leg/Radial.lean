module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Local

/-!
# Replacing the inner center cutoff by frozen radial legs

The error is the sum of a first test difference and a term supported
on double contact. Both have positive powers at suitable fractional
radii. No estimate of a signed angular cancellation is used here.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice.Leg

def radialError (j : ℕ) (F : Config 2 (n+1) → ℝ) (G : Fin n → Config 2 (n+1) → ℝ)
    (Y : Config 2 (n+1)) : ℝ :=
  (1 - centerMask n j Y) * F Y - ∑ k, radial j k Y * G k Y

theorem radialError_eq (j : ℕ) (F : Config 2 (n+1) → ℝ) (G : Fin n → Config 2 (n+1) → ℝ)
    (Y : Config 2 (n+1)) :
    radialError j F G Y = ∑ k, (radial j k Y * (F Y - G k Y) + overlap j k Y * F Y) := by
  have he : ∑ k, legMask j true k Y = 1 - centerMask n j Y := legMask_sum j true Y
  rw [radialError, ← he, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold overlap
  ring

theorem radialError_bound {j : ℕ} {r D T : ℝ} {F : Config 2 (n+1) → ℝ}
    {G : Fin n → Config 2 (n+1) → ℝ} (hj : 2 * shellSize j ≤ r) (hF : Integrable F)
    (hd : (∫ Y in {Y | NearPair r Y}, |F Y|) ≤ D)
    (ht : ∀ k, IntegrableOn (fun Y => F Y - G k Y) (ball k r) ∧
      (∫ Y in ball k r, |F Y - G k Y|) ≤ T) :
    Integrable (radialError j F G) ∧
    (∫ Y, |radialError j F G Y|) ≤ (n : ℝ) * (T + D) := by
  let H (k : Fin n) (Y : Config 2 (n+1)) :=
    radial j k Y * (F Y - G k Y) + overlap j k Y * F Y
  have hh (k : Fin n) : Integrable (H k) ∧ (∫ Y, |H k Y|) ≤ T + D := by
    obtain ⟨hi, h1⟩ := cut_abs (measurable_ball k r) (ht k).1
      (radial_continuous j k) (radial_le j k) (fun _ => radial_near hj)
    obtain ⟨hi', h2⟩ := cut_abs (measurableSet_nearPair n r) hF.integrableOn
      (overlap_continuous j k) (overlap_le j k) (fun _ => overlap_near hj)
    have he : Integrable (H k) := hi.add hi'
    refine ⟨he, (integral_mono he.abs (hi.abs.add hi'.abs) (fun Y => abs_add_le _ _)).trans ?_⟩
    exact (integral_add hi.abs hi'.abs).trans_le (add_le_add (h1.trans (ht k).2) (h2.trans hd))
  rw [show radialError j F G = fun Y => ∑ k, H k Y from funext (radialError_eq j F G)]
  exact sum_abs hh

private theorem scaled_radius (C : ℝ) (t : Spacing) (γ : ℝ) :
    C * t.val ^ γ * (t.val ^ γ / t.val)^3 = C * t.val ^ (4*γ - 3) := by
  have h3 : t.val ^ (3:ℝ) = t.val ^ (3:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast t.val 3
  have h4 : (t.val ^ γ) ^ (4:ℝ) = (t.val ^ γ) ^ (4:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (t.val ^ γ) 4
  rw [Real.rpow_sub t.property, mul_comm (4:ℝ), Real.rpow_mul t.property.le,
    h3, h4, div_pow]
  ring

/-- The entire inner center contribution, up to a power-decaying error,
is a sum of single radial terms whose corresponding tests are frozen. -/
theorem radial_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {γ : ℝ} (hγ : 3 < γ*(6 - 4*Δ)) (hγ' : γ ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ t in (atBot : Filter Spacing),
      ∀ j : ℕ, 2 * shellSize j ≤ d * t.val ^ γ →
        let F := fun Y : Config 2 (n+1) =>
          magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Y 0, Fin.tail Y)
        let G := frozen K Δ B t f A
        Integrable (radialError j F G) ∧ (∫ Y, |radialError j F G Y|) ≤ C * t.val ^ η := by
  have hγ0 := (choose_power h.lower h.upper hγ hγ').1
  have hp : 0 < 4*γ - 3 := by linarith
  obtain ⟨D,η,hD,hη,hd'⟩ := double_mass hν hS h B hf hA hd hγ hγ'
  obtain ⟨C,hC,hc⟩ := freeze_bound hν hS h B hf hA hd
  refine ⟨(n : ℝ) * (C+D) + 1, min (4*γ-3) η, by positivity, lt_min hp hη, ?_⟩
  filter_upwards [hd',eventually_le_atBot (⟨1,one_pos⟩ : Spacing)] with t ht h1 j hj
  intro F G
  have h1' : t.val ≤ 1 := h1
  have hu : t.val ≤ t.val ^ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge t.property h1' hγ'
  have hF : Integrable F := integrable_magneticSplit h.moments h.primary B t hf hA
  have hb := radialError_bound (G := G) hj hF ht
    (hc t h1' _ hu (Real.rpow_le_one t.property.le h1' (by linarith : 0 ≤ γ)))
  refine ⟨hb.1,hb.2.trans ?_⟩
  rw [scaled_radius]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg t.property.le _))
  rw [mul_assoc (n : ℝ), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge t.property h1' (min_le_left _ _)) hC.le)
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge t.property h1' (min_le_right _ _)) hD.le))
      (Nat.cast_nonneg _)

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
