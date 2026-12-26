module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Aspect
import Mathlib.Tactic

/-! A common physical field compares the upper-end magnetizations at widths L and 2L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}
open Excess (upper lower)
variable {δ : ℝ}

theorem lower_twice (δ : ℝ) (L : ℕ+) :
    (2:ℝ)^δ * lower δ (2*L) = lower δ L := by
  rw [Excess.lower_eq, upper_twice, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2:ℝ)^δ ≠ 0), one_mul, Excess.lower_eq]

theorem Estimate.near_double (he : Estimate N β ρ m 1 (lower δ) (upper δ))
    (hδ : 0 < δ) (hd : δ < 1) {t : ℕ+ → ℝ}
    (ht : ∀ L, t L ∈ Set.Ioo (upper δ L / 4) (2 * (upper δ L / 4))) :
    Tendsto (fun L => lower δ L * (velocity N (2*L) β ρ m 1 (4*t L) -
      velocity N (2*L) β ρ m 1 (upper δ (2*L)))) widths (𝓝 0) := by
  have hi : ∀ᶠ L in widths, 4*t L ∈ Set.Icc (upper δ (2*L)/4) (2*upper δ (2*L)) := by
    filter_upwards with L
    constructor
    · linarith only [(ht L).1,upper_twice_le hd.le L,Excess.upper_pos δ L]
    linarith only [(ht L).2,Excess.upper_double hδ L]
  have hu := (he.near (Span.standard hδ hd) Excess.double_width (t := fun L => 4*t L)
    hi).const_mul ((2:ℝ)^δ)
  rw [mul_zero] at hu
  exact hu.congr fun L => by rw [← mul_assoc, lower_twice]

theorem Estimate.doubling (he : Estimate N β ρ m 1 (lower δ) (upper δ))
    (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1)
    (h₁ : Excess.High N β ρ m (fun L => upper δ L / 4))
    (h₂ : Excess.High N β ρ m (fun L => upper δ L / 2)) :
    Tendsto (fun L => (L.val : ℝ) * lower δ L *
      (magnetic N (2*L) β ρ m 1 (upper δ (2*L)) - magnetic N L β ρ m 1 (upper δ L)))
        widths (𝓝 0) := by
  have ht : Tendsto (fun L => Excess.gap N L β ρ m (2 * (upper δ L/4))) widths (𝓝 0) :=
    Tendsto.congr (fun L => by rw [show 2*(upper δ L/4) = upper δ L/2 by ring]) h₂
  obtain ⟨t,hp,hg⟩ := sample_derivative (fun L => Excess.gap_deriv N L β ρ m)
    (fun L => div_pos (Excess.upper_pos _ L) (by norm_num))
    ((Excess.upper_far hδ).atTop_div_const (by norm_num : (0:ℝ) < 4)) h₁ ht
  have hx : ∀ᶠ L in widths, t L ∈ Set.Icc (upper δ L / 4) (2 * upper δ L) :=
    .of_forall fun L => ⟨(hp L).1.le,by linarith only [Excess.upper_pos δ L,(hp L).2]⟩
  have h := ((((Excess.lower_small hδ).mul hg).sub
    ((he.near_double hδ hd hp).const_mul 4)).add
    ((he.near_id (Span.standard hδ hd) hx).const_mul 8)).div_const (8 * (ρ/m))
  rw [mul_zero, mul_zero, sub_zero, mul_zero, add_zero, zero_div] at h
  refine h.congr fun L => ?_
  simp only [Excess.slope, velocity_eq, Excess.twice_val, drive, Nat.cast_one]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
