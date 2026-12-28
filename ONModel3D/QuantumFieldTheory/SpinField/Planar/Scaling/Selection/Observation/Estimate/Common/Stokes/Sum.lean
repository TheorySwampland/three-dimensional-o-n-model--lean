module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Volume

/-! The absolute cumulative error on the active root set beats
every fixed power of the observation error. This holds before
summing against either signed external test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed.Construction Filter
open Mesh Response
open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Ward.Stream (active active_subset)

variable {ν : Grid.Law} {α κ ξ σ A C : ℝ} {k : ℕ}

theorem summed (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (hC : 0 < C)
    (N : ℕ) (P p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let b := mesh n
      let m := Contact.width ξ (2*σ) t
      let M := Cover.horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin N → Site}, (∀ i j, i ≠ j → (m:ℝ) ≤ ‖x i - x j‖) →
        ∀ B : Potential,
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ C*u^(-P)) →
        ∀ l : Fin N → Fin 2,
        b.val^3 * ∑ a ∈ active M m x,
          |pairing ν (full ν W H k n h (depth A h) B a) a (probe z n h l x) -
           pairing ν (linearArray ν W H k A B h n a) a (probe z n h l x)| ≤
             error ξ t ^ p := by
  have he := pointwise hν W H hk hp hA hξ hξ₁ hσ hδ hC N P (p+1+6*σ)
  filter_upwards [he,volume_saving hξ hξ₁ hσ p] with t ht hv
  intro n h u b m M z x hx B hB l
  refine le_trans ?_ hv
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg b.property.le 3)
  refine le_trans (b := ∑ _a ∈ active M m x, 2 * error ξ t ^ (p+1+6*σ)) ?_ ?_
  · refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨h₁,h₂⟩ := active_distance hx ha
    exact ht h₁ h₂ B hB l
  rw [Finset.sum_const,nsmul_eq_mul]
  have := Speed.error_pos ξ t
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Finset.card_le_card (active_subset M m x))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
