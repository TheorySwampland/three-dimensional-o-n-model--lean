module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Scale
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform comparison of every fixed zoom with its own box unit.
The mass cutoff is used only after fixing the physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (zoom)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
variable {G : ℝ → ℝ} {η c C r s : ℝ}

theorem zoom_floor (hu : ∀ i, 0 < u i) (ht : Tendsto u atTop atTop)
    (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun j => (zoomMesh s hs (reciprocal (u j) (hu j))).val *
      ⌊r * s * (u j : ℝ)⌋₊) atTop (𝓝 r) := by
  have hn : Tendsto (fun j => (u j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have h := ((tendsto_nat_floor_mul_div_atTop (mul_pos hr hs).le).comp hn).const_mul s⁻¹
  rw [show s⁻¹ * (r * s) = r by field_simp] at h
  simpa only [zoomMesh, Dilation.mesh, reciprocal, mul_assoc, div_eq_inv_mul, Function.comp_apply]
    using h

theorem zoom_radius (h : HeatedLimit ν S p T q u Q P) (hs : 0 < s) :
    ∀ᶠ j in atTop, meshRadius (zoomMesh s hs (reciprocal (u j) (h.pos j))) =
      ⌊s * (u j : ℝ)⌋₊ := by
  have ha := zoomMesh_vanishing (vanishing_reciprocal h.strict h.pos) hs
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with j hj
  rw [meshRadius_eq_floor hj]
  simp only [zoomMesh, Dilation.mesh, reciprocal, mul_inv, inv_inv]

theorem zoom_unit_limit (h : HeatedLimit ν S p T q u Q P)
    (hl : AxisLimit ν S p T q u h.pos G) (hs : 0 < s) (hg : 0 < G s) :
    Tendsto (fun j =>
      (zoomUnit (probeUnit ν S p (reciprocal (u j) (h.pos j))) hg).val ^ 2 *
        axial (row T q (u j)) (meshRadius (zoomMesh s hs (reciprocal (u j) (h.pos j)))))
      atTop (𝓝 1) := by
  have ht := zoom_axis h hl hs hg zero_lt_one
  simp only [one_mul, div_self hg.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [zoom_radius h hs] with j hj
  rw [hj]

theorem zoom_lower (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hl : AxisLimit ν S p T q u h.pos G) (hs : 0 < s) (hg : 0 < G s) :
    Lower (zoom P G s) (gridDecayConstant * ((1 / 2)⁻¹ ^ 3 + (1 / 2)⁻¹) / (1 / 2)) := by
  have hn := h.strict.tendsto_atTop
  have ha := zoomMesh_vanishing (vanishing_reciprocal h.strict h.pos) hs
  refine lower_of_axial (y := fun j => meshRadius (zoomMesh s hs (reciprocal (u j) (h.pos j))))
    hS ha (zoom_limit hS h hs hg) (eventually_input hT hq hn)
    (by norm_num) (by norm_num) ?_
    ((zoom_unit_limit h hl hs hg).eventually_const_le (by norm_num))
  have ht := (zoom_floor h.pos hn hs zero_lt_one).eventually_const_le
    (show (1 : ℝ) / 2 < 1 by norm_num)
  filter_upwards [zoom_radius h hs, ht] with j hj h₀
  rw [hj]
  simpa only [one_mul] using h₀

/-- The field multiplier in a zoom is controlled uniformly in the
physical radius. This is the only use of strict box growth here. -/
theorem zoom_bound (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ D > (0 : ℝ), ∀ (s : ℝ) (hs : 0 < s) (hp : 0 < G s),
      BoxBound (fun i => row T q (u i))
        (fun i => zoomMesh s hs (reciprocal (u i) (h.pos i)))
        (fun i _ => zoomUnit (probeUnit ν S p (reciprocal (u i) (h.pos i))) hp) D := by
  obtain ⟨N, d, _, hd, hden⟩ := hg.density hη hc
  refine ⟨2 / d, by positivity, fun s hs hp => ?_⟩
  have hn := h.strict.tendsto_atTop
  have ha := zoomMesh_vanishing (vanishing_reciprocal h.strict h.pos) hs
  refine box_bound_of_density ha (eventually_input hT hq hn) hd ?_
    ((zoom_unit_limit h hl hs hp).eventually_le_const one_lt_two)
  filter_upwards [eventually_band hT hq hn, eventually_short hT hq hn hz s,
    (meshRadius_tendsto ha).eventually_ge_atTop N, zoom_radius h hs] with i hi hm hN hr
  refine hden _ hi _ hN (hm _ ?_)
  rw [hr]
  exact Nat.floor_le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
