module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Step

/-! Two caps of equal angular radius are compared at the same
physical scale. The only invariant of the pair is its chord length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Real Filter MeasureTheory
open Latitude (belt widths)
open Loop.Ratio (radius)

structure Law (F : ℝ × ℝ → Set ℂ → ℝ) (t : ℝ × ℝ → ℝ) : Prop where
  cap : ∀ {θ d d' φ φ' : ℝ}, θ ∈ belt →
    d ∈ insert θ (Icc 0 (1/100)) → d' ∈ insert θ (Icc 0 (1/100)) →
    ∀ᵐ r : ℝ, r ∈ widths →
    Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.cap (θ,r) d φ) →
    Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.cap (θ,r) d' φ') →
    F (θ,r) (Bow.cap (θ,r) d φ) = F (θ,r) (Bow.cap (θ,r) d' φ')
  join : ∀ {θ d d' φ ψ φ' ψ' : ℝ}, θ ∈ belt →
    d ∈ insert θ (Icc 0 (1/100)) → d' ∈ insert θ (Icc 0 (1/100)) →
    sin d * |sin ((φ-ψ)/2)| = sin d' * |sin ((φ'-ψ')/2)| →
    sin d * |sin ((φ-ψ)/2)| ≤ 1/100 →
    ∀ᵐ r : ℝ, r ∈ widths →
    Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.join (θ,r) d φ ψ) →
    Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.join (θ,r) d' φ' ψ') →
    F (θ,r) (Bow.join (θ,r) d φ ψ) = F (θ,r) (Bow.join (θ,r) d' φ' ψ')

theorem Law.rise {F : ℝ × ℝ → Set ℂ → ℝ} {t : ℝ × ℝ → ℝ} {θ d d' φ ψ φ' ψ' : ℝ} (h : Law F t)
    (ht : θ ∈ belt) (hd : d ∈ insert θ (Icc 0 (1/100))) (hd' : d' ∈ insert θ (Icc 0 (1/100)))
    (he : sin d * |sin ((φ-ψ)/2)| = sin d' * |sin ((φ'-ψ')/2)|)
    (hl : sin d * |sin ((φ-ψ)/2)| ≤ 1/100) :
    ∀ᵐ r : ℝ, r ∈ widths →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.cap (θ,r) d φ) →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.cap (θ,r) d' φ') →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.join (θ,r) d φ ψ) →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.join (θ,r) d' φ' ψ') →
      Bow.rise (F (θ,r)) (θ,r) d φ ψ = Bow.rise (F (θ,r)) (θ,r) d' φ' ψ' := by
  filter_upwards [h.cap (φ := φ) (φ' := φ') ht hd hd',h.join ht hd hd' he hl] with r hc hj hr ha hb hu hv
  exact congrArg₂ (· - ·) (hj hr hu hv) (hc hr ha hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
