module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Difference
import Mathlib.Tactic.Linarith

/-! The wired ratio need not converge at every mesh size. Its
cluster value differs from the radial coefficient by the improved
power divided by the positive magnetic pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open Critical
open Stress (ConformalLaw)

variable {μ : FieldLaw 2} {X Y U : Row} {Δ α c r lo hi A B t p : ℝ} {s : Spacing}

theorem choose_radius (hr : 0 < r) (hα : 0 < α) (hc : 0 < c)
    (hlo : 0 < lo) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ R ≤ r ∧ ∀ s : Spacing, s.val ≤ R →
      B * s.val^(2*α) ≤ lo/2 * c := by
  let t := lo/2*c / (B+1)
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < 2*α := by positivity
  refine ⟨min r (t^((2*α)⁻¹)),lt_min hr (by positivity),min_le_left _ _,fun s hs => ?_⟩
  have he := Real.rpow_le_rpow s.property.le (hs.trans (min_le_right _ _)) hp.le
  rw [Real.rpow_inv_rpow ht.le hp.ne'] at he
  refine (mul_le_mul_of_nonneg_left he hB).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity : B+1 ≠ 0)

theorem Radial.shrink (h : Radial μ Δ α r lo hi A B X U) {R : ℝ} (hR : R ≤ r) :
    Radial μ Δ α R lo hi A B X U := fun s hs => h s (hs.trans hR)

theorem Radial.interval (h : Radial μ Δ α r lo hi A B X U)
    (hc : ConformalLaw μ Δ) (hu : U.localCell) (hs : X.square μ) (hv : U.square μ)
    (hx : X.localCell) (hn : Row.pair μ U U = 1)
    (hc₀ : 0 < c) (hlo : 0 < lo) (ht : s.val ≤ r)
    (href : c * s.val^(2*Δ) ≤ form μ Δ s (U.anchor Δ) (U.anchor Δ))
    (hsmall : B * s.val^(2*α) ≤ lo/2 * c) :
    Sphere.coefficient μ Δ s (X.anchor Δ) (U.anchor Δ) ∈ Set.Icc (lo/2) (hi+lo/2) := by
  let D := form μ Δ s (U.anchor Δ) (U.anchor Δ)
  have hD : 0 < D := (mul_pos hc₀ (Real.rpow_pos_of_pos s.property _)).trans_le href
  obtain ⟨b,hb,hb'⟩ := (h s ht).2
  have he := hb' U hu hv
  rw [sub_pair hs hv (hv.remote hc hu s),hn,Real.sqrt_one,mul_one,
    ← Row.form_anchor hc hx.1 hu,← Row.form_anchor hc hu.1 hu] at he
  have hd : |Sphere.coefficient μ Δ s (X.anchor Δ) (U.anchor Δ) - b| ≤ lo/2 := by
    rw [Sphere.coefficient,div_sub' hD.ne',mul_comm (form _ _ _ _ _) b,abs_div,abs_of_pos hD,
      div_le_iff₀ hD]
    refine he.trans ?_
    rw [Real.rpow_add s.property,mul_comm (s.val^(2*Δ)),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg s.property.le _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left href (by positivity))
  exact ⟨by linarith only [hb.1,(abs_le.mp hd).1],
    by linarith only [hb.2,(abs_le.mp hd).2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
