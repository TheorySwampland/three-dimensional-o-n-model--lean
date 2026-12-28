module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Identity

/-! Two separate critical wall bounds suffice. They hold almost
everywhere in the original free law, so choosing representatives
under a weakened law is unnecessary for the critical estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable)

/-- The one-wall bounds of the charged pair, with the actual one-cut
marginal densities and the physical normalizations of the two legs. -/
structure Cover (p : Wall.Pair) (B K n : ℕ) (d C : ℝ) : Prop where
  near : ∀ᵐ σ ∂Wall.vacuum,
    Wall.nearScale B K d * p.front σ ≤ C * Cover.innerDensity p B K n σ
  far : ∀ᵐ σ ∂Wall.vacuum,
    Wall.farScale B d * p.back σ ≤ C * Cover.outerDensity p B n σ

namespace Cover

variable {B K n : ℕ} {p : Wall.Pair} {d C D : ℝ}

theorem product (h : Cover p B K n d C) (hC : 0 ≤ C) :
    ∀ᵐ σ ∂Wall.vacuum, (Wall.nearScale B K d * p.front σ) * (Wall.farScale B d * p.back σ) ≤
      C^2 * (innerDensity p B K n σ * outerDensity p B n σ) := by
  filter_upwards [h.near,h.far] with σ hi ho
  have hf : 0 ≤ Wall.farScale B d * p.back σ :=
    mul_nonneg (by unfold Wall.farScale; positivity) (p.back_nonneg σ)
  rw [sq,mul_mul_mul_comm C C]
  exact mul_le_mul hi ho hf (mul_nonneg hC (inner_nonneg p B K n σ))

theorem comparison (h : Cover p B K n d C) (hg : Wall.Geometry p B K n)
    (hC : 0 ≤ C) (hq : quotient B K n ≤ D) :
    DoubleComparison p B K n d (C^2 * D) := by
  rintro f hm hs hp ⟨M,hM⟩
  have hf : IsBoundedObservable f :=
    ⟨hm,M,fun σ => (abs_of_nonneg (hp σ)).trans_le (hM σ)⟩
  have hi := (IsBoundedObservable.of_continuous p.front.continuous).smul (Wall.nearScale B K d)
  have ho := (back_bounded p).smul (Wall.farScale B d)
  have hw := (IsBoundedObservable.of_continuous (innerDensity p B K n).continuous).mul
    (outer_bounded hg)
  have he := (mul_le_mul_of_nonneg_left hq (sq_nonneg C))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (integral_nonneg hp))
  rw [mul_assoc (C^2),← identity hg hf hs,← integral_const_mul]
  refine integral_mono_ae (((hi.mul ho).mul hf).integrable (XY.freeState betaChi))
    (((hw.mul hf).integrable (XY.freeState betaChi)).const_mul (C^2)) ?_
  filter_upwards [h.product hC] with σ hσ
  exact (mul_le_mul_of_nonneg_right hσ (hp σ)).trans_eq (mul_assoc _ _ _)

end Cover

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
