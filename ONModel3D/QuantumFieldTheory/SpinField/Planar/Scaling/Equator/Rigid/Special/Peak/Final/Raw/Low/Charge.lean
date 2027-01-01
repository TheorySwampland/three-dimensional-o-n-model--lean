module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate an estimate with the annular center still frozen.
This version accepts the screening bound before angular integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open Raw.Radial (Region Variables speed length panel)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open Raw.Radial (Data weight total)

variable {d : Data}

def Affordable (d : Data) (C K ε a R E : ℝ) (m : ℕ) :=
  ∀ u x, Raw.Radial.Region d.s u R x →
    let B := Source.Gate.scale d.t d.s u x
    let S := K*Final.Moment.mixedScale a B (Source.Gate.width d.s)
      (Profile.span d.s) (1/40) C
    ∃ G ≥ (0:ℝ), Cost m C K ε (1/40) a B (panel d.t d.s u R d.h x) (S*G) ∧
      Raw.Radial.weight d.s u R x * G ≤ E

theorem localized :
    ∃ H > (0:ℝ), ∀ {d : Data}, d.Valid →
      ∀ {C K ε a R E : ℝ} {m}, 1 ≤ C → 1 ≤ K → d.ready C K ε a m →
      R ≤ 10*d.upper → Affordable d C K ε a R E m →
      ∀ u x, Raw.Radial.Region d.s u R x →
        R^3 * |∫ v, (panel d.t d.s u R d.h x).portion d.F d.w d.ε
          (Angular.sector d.s d.n R) v| ≤ H*Raw.Radial.total d.s C K a*E := by
  obtain ⟨D,hD,h⟩ := Tile.local_bound
  obtain ⟨J,hJ,hj⟩ := Angular.sector_bound
  refine ⟨D*J,mul_pos hD hJ,?_⟩
  intro d e C K ε a R E m hc hk hd hr hE u x hx
  let P := panel d.t d.s u R d.h x
  let B := Source.Gate.scale d.t d.s u x
  let S := K*Final.Moment.mixedScale a B (Source.Gate.width d.s)
      (Profile.span d.s) (1/40) C
  have he : 0 ≤ S := by
    have hi := zero_lt_one.trans_le hc
    have hK := zero_lt_one.trans_le hk
    have hw := width_pos e.curve
    have hl := hx.variables.unit
    have hB := hx.scale_lower e.time.1
    have hb : 0 < B := hw.trans_le hB
    unfold S Final.Moment.mixedScale
    positivity
  obtain ⟨G,hG,h₁,h₂⟩ := hE u x hx
  have hp := Tile.single (hx.wide d.t e.thin)
  have hb := hd R hx.positive hr u x hx _ h₁
  have hh := h hp rfl e.law e.space e.bounded e.field e.positive
    (Data.clear e P rfl rfl R) (mul_nonneg he hG) hb (hj hp hx.positive hx.radial.2 d.n)
  refine (mul_le_mul_of_nonneg_left hh (pow_pos hx.positive 3).le).trans ?_
  have h₃ := hx.reduction e.time hc hk d.h a
  have h₄ := mul_le_mul_of_nonneg_right h₃ hG
  rw [mul_assoc (Raw.Radial.total _ _ _ _)] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₂ (Radial.total_pos e.curve hc hk a))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₅ (mul_pos hD hJ).le).trans_eq ?_)
  · unfold S B
    ring
  ring

theorem band :
    ∃ H > (0:ℝ), ∀ {d : Data}, d.Valid →
      ∀ {C K ε a R E : ℝ} {m}, 1 ≤ C → 1 ≤ K → d.ready C K ε a m →
      0 < R → 0 ≤ E → Affordable d C K ε a R E m →
      |d.band R| ≤ H*Raw.Radial.total d.s C K a*E := by
  obtain ⟨H,hH,hh⟩ := uniform_cover
  obtain ⟨D,hD,hd⟩ := localized
  have hp := zero_lt_one.trans_le hH
  refine ⟨H*D,mul_pos hp hD,?_⟩
  intro d e C K ε a R E m hc hk h hr he hE
  have ht := Radial.total_pos e.curve hc hk a
  by_cases hb : R ≤ 10*d.upper
  · have hl (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
        |∫ x, d.slice R u x| ≤ H*D*Raw.Radial.total d.s C K a*E := by
      let A := Radial.extent d.s u R
      have ha : 0 < A := Radial.extent_pos e.curve hu.1 hr
      have hs : A ≤ R/1000 := by
        unfold A at *
        linarith only [Radial.extent_small e.curve hu.1 hr,ha]
      refine (hh A R (D*Raw.Radial.total d.s C K a*E/R^3) ha hs (by positivity) _
        (Data.slice_continuous e hu.1) ?_ ?_).trans_eq ?_
      · intro x hx
        change Angular.shell R x * d.read u x ≠ 0 at hx
        exact Angular.shell_location hr (left_ne_zero_of_mul hx)
      · intro x hx
        rw [le_div_iff₀ (pow_pos hr 3),mul_comm]
        simp only [Data.slice_eq]
        exact hd e hc hk h hb hE _ _ ⟨e.curve,hu,hr,hx⟩
      field_simp
    unfold Data.band
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H*D*Raw.Radial.total d.s C K a*E) ?_).trans ?_
    · intro u hu
      rw [uIoc_of_le zero_le_one] at hu
      rw [Real.norm_eq_abs]
      exact hl u ⟨hu.1.le,hu.2⟩
    simp
  rw [Data.band_zero e hr (Or.inr (by linarith only [lt_of_not_ge hb])),abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
