module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Cover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Average over the centers of the small patches. The resulting
shell charge is uniform in the gate and in the sensor radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} {C K ε D : ℝ} {m : ℕ}

theorem shell_bound :
    ∃ D > (0:ℝ), ∀ {d : Data}, d.Valid →
      ∀ {C K ε a : ℝ} {m}, 1 ≤ C → 1 ≤ K → 0 < ε → d.ready C K ε a m →
      ∀ {u R}, u ∈ Icc (0:ℝ) 1 → 0 < R → R ≤ 10*d.upper →
      |∫ x, d.slice R u x| ≤ D*rate d.s C K a * envelope (length d.s R) u := by
  obtain ⟨H,hH,hh⟩ := uniform_cover
  obtain ⟨J,hJ,hj⟩ := patch_bound
  have hp := zero_lt_one.trans_le hH
  refine ⟨H*J,mul_pos hp hJ,?_⟩
  intro d e C K ε a m hc hk hε hd u R hu hr hb
  have ha := extent_pos e.curve hu.1 hr
  have hl : extent d.s u R ≤ R/1000 := by
    linarith only [extent_small e.curve hu.1 hr,ha]
  let E := J*(rate d.s C K a * envelope (length d.s R) u)
  have he : 0 ≤ E := mul_nonneg hJ.le (mul_nonneg (rate_nonneg e.curve hc hk a)
    (envelope_pos (div_pos hr (width_pos e.curve)) hu.1).le)
  refine (hh _ R (E/R^3) ha hl (div_nonneg he (by positivity)) _
    (slice_continuous e hu.1) ?_ ?_).trans_eq ?_
  · intro x hx
    change Angular.shell R x * d.read u x ≠ 0 at hx
    exact Angular.shell_location hr (left_ne_zero_of_mul hx)
  · intro c h
    rw [le_div_iff₀ (pow_pos hr 3),mul_comm]
    simp only [slice_eq]
    exact hj e hc hk hε hd hb (show Region d.s u R c from ⟨e.curve,hu,hr,h⟩)
  unfold E
  field_simp

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
