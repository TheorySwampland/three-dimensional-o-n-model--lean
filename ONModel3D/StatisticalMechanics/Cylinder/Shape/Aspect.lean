module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Near
import Mathlib.Tactic

/-! Sample the derivative of the pressure contrast at a common field before comparing different aspect ratios. -/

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

theorem sample_derivative {f g : ℕ+ → ℝ → ℝ}
    (hd : ∀ L t, HasDerivAt (f L) (g L t) t)
    (hp : ∀ L, 0 < b L) (hb : Tendsto b widths atTop)
    (h₁ : Tendsto (fun L => f L (b L)) widths (𝓝 0))
    (h₂ : Tendsto (fun L => f L (2 * b L)) widths (𝓝 0)) :
    ∃ t : ℕ+ → ℝ, (∀ L, t L ∈ Set.Ioo (b L) (2 * b L)) ∧
      Tendsto (fun L => g L (t L)) widths (𝓝 0) := by
  have he (L : ℕ+) := exists_hasDerivAt_eq_slope (f L) (g L)
    (show b L < 2 * b L by linarith only [hp L])
    (fun x _ => (hd L x).continuousAt.continuousWithinAt) (fun x _ => hd L x)
  choose t ht hg using he
  refine ⟨t,ht,((h₂.sub h₁).div_atTop hb).congr fun L => ?_⟩
  rw [hg, show 2*b L - b L = b L by ring]

def variation (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  logAt N L β ρ m r t - r * logAt N L β ρ m 1 t

theorem variation_deriv (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :
    HasDerivAt (variation N L β ρ m r) (velocity N L β ρ m r t - r * velocity N L β ρ m 1 t) t :=
  (logAt_deriv N L β ρ m r t).fun_sub ((logAt_deriv N L β ρ m 1 t).const_mul (r:ℝ))

theorem Anchor.of_cube (hc : Anchor N β ρ m 1 a b)
    (hρ : 0 < ρ) (hm : 0 < m) (hs : Span a b) (hp : ∀ L, 0 < b L)
    (he : Estimate N β ρ m 1 a b) (hr : Estimate N β ρ m r a b)
    (h₁ : High N β ρ m r b) (h₂ : High N β ρ m r (fun L => 2*b L)) :
    Anchor N β ρ m r a b := by
  obtain ⟨t,ht,hd⟩ := sample_derivative (fun L => variation_deriv N L β ρ m r) hp hs.far h₁ h₂
  have hi : ∀ᶠ L in widths, t L ∈ Set.Icc (b L / 4) (2 * b L) :=
    .of_forall fun L => ⟨by linarith only [hp L,(ht L).1], (ht L).2.le⟩
  have h := (((hs.left.mul hd).sub (hr.near_id hs hi)).add
    ((he.near_id hs hi).const_mul (r:ℝ))).div_const (drive ρ m r)
  rw [mul_zero, sub_zero, mul_zero, add_zero, zero_div] at h
  have hh := h.add hc
  rw [zero_add] at hh
  have hr' := NeZero.pos r
  refine hh.congr fun L => ?_
  simp only [velocity_eq, drive, Nat.cast_one]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
