module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Cutoff

/-! Bounded magnetic recovery at fixed cuts kills the full
orthogonal complement of a finite band. The exponent is chosen here
from the four-arm bound. No estimate uniform in moving cutoffs is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Magnify (Ready Rate)
open Correlation (tick tick_unit tick_add)
open Stress.Fixed.Construction.Trim (clip clip_error)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ}
    {Δ p C M K : ℝ} {n j k : ℕ}

open Stress.Insertion.Radial hiding Band
open Correlation (tick tick_unit)
variable {U : ScalarStressKernel 2 (Fin 2)} {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space U Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ} {J : ℝ}

/-- Test a bounded exterior observation against a wall at fixed
height. Removing the clipping costs just the lost first moment. -/
def Recovery (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ)
    (f : F →ₗ[ℝ] Space U Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) : Prop :=
  ∀ A, ∃ D > (0:ℝ), ∀ j k : ℕ, ∀ T > (0:ℝ), ∀ ε > (0:ℝ),
    ∀ᶠ i in atTop, |R j i A| ≤ D *
      (loss L G H r S z (j+4+k) T i + T * ‖flow U Δ (tick k) (f A)‖) + ε

variable {D : ℝ} {A : F} {ℓ : ℕ}
    (h : Trial L G H r S z Δ p C M K n) (hr : Recovery L G H r S z f R)

include h hr

theorem estimate (A : F) :
    ∃ D > (0:ℝ), ∀ j k ℓ : ℕ, max 7 n ≤ ℓ → ∀ ε > (0:ℝ),
      ∀ᶠ i in atTop, |R j i A| ≤ D * (height M K p (j+4+k+ℓ) *
        (price (-(4*Δ)) ℓ + ‖flow U Δ (tick k) (f A)‖)) + ε := by
  obtain ⟨D,hD,he⟩ := hr A
  refine ⟨D,hD,fun j k ℓ hℓ ε hε => ?_⟩
  filter_upwards [he j k _ (height_pos h.lower h.one p (j+4+k+ℓ)) ε hε,
    h.clipping (j+4+k) hℓ] with i hi hl
  rw [mul_add (height _ _ _ _)]
  exact hi.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left hl _) hD.le) _)

theorem bounded (A : F) :
    ∃ D : ℝ, ∀ j, ∀ᶠ i in atTop, |R j i A| ≤ D * price p j := by
  obtain ⟨D,_,he⟩ := estimate h hr A
  let ℓ := max 7 n
  refine ⟨D * (height M K p (4+ℓ) *
    (price (-(4*Δ)) ℓ + ‖flow U Δ (tick 0) (f A)‖)) + 1,fun j => ?_⟩
  filter_upwards [he j 0 ℓ le_rfl _ (price_pos p j)] with i hi
  refine hi.trans_eq ?_
  rw [Nat.add_zero,add_assoc j,height,height,price_add p j]
  ring

theorem high (hc : U.IsConformal (fun _ => Δ)) (ho : BoundedOrbit U Δ)
    {d : ℕ} (hd : 0 < d) (hpay : p + d*p < d*(4*Δ))
    (h₀ : 0 ≤ J) (hJ : p + d*p < J)
    (j : ℕ) (A : F) (hA : f A ∈ (Stress.Insertion.Radial.Band U Δ J)ᗮ) :
    Tendsto (fun i => R j i A) atTop (𝓝 0) := by
  obtain ⟨D,hD,he⟩ := estimate h hr A
  have ht := (cutoff hpay hJ M K ‖f A‖ (j+4)).const_mul D
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk,hs⟩ := ((eventually_ge_atTop (max 7 n)).and
    (ht.eventually_lt_const (half_pos hε))).exists
  have hℓ : max 7 n ≤ d*k := hk.trans (Nat.le_mul_of_pos_left _ hd)
  have hh := Stress.Multiple.Expansion.orthogonal_decay hc ho h₀ (tick_unit k) hA
  filter_upwards [he j k (d*k) hℓ _ (half_pos hε)] with i hi
  rw [Real.dist_eq,sub_zero]
  have hh' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hh (price (-(4*Δ)) (d*k)))
      (height_pos h.lower h.one p (j+4+k+d*k)).le) hD.le
  exact (hi.trans (add_le_add_left hh' _)).trans_lt
    ((add_lt_add_of_lt_of_le hs le_rfl).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
