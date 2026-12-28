module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Critical.GridDecay
import Mathlib.Tactic.Linarith

/-! A uniform covariance bound off the diagonal in any fixed probe
unit. On a realizing sequence the change to a comparable moving mesh
is read from the dilation of the limiting law itself. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical NonGaussian Collision Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
  {a b : ℕ → Spacing} {r : ℝ}

theorem box_separated (hν : IsFreeBoundaryState betaChi ν) :
    SeparatedBound ν (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg) := by
  let hv := Mesh.input_of_free hν
  have hC := gridDecayConstant_pos
  refine ⟨hν, fun t ht => ⟨gridDecayConstant * ((t / 2)⁻¹ ^ 3 + (t / 2)⁻¹), by positivity, ?_⟩⟩
  filter_upwards [tendsto_spacing_zero.eventually_le_const (half_pos ht)] with a ha x hx
  have hfar : t / 2 ≤ dist (latticePoint a.val 0) (latticePoint a.val x) := by
    rw [dist_sample_site, dist_zero_left]
    linarith only [ha, hx]
  have h := grid_spinTwoPoint hv.reflected hv.symmetric hv.positive.twoPoint_nonneg a 0 x
    (half_pos ht) hfar
  rw [sub_zero, ← cell_volume_mul_unit hv.positive.twoPoint_nonneg, mul_pow, ← pow_mul,
    mul_assoc, mul_comm _ (a.val ^ 6)] at h
  exact le_of_mul_le_mul_left h (pow_pos a.property 6)

theorem probe_separated (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) : SeparatedBound ν (probeUnit ν S p) := by
  obtain ⟨L, _, hL, _, hc⟩ := probe_comparable hν hS hp
  refine ⟨hν, fun t ht => ?_⟩
  obtain ⟨C, hC, hb⟩ := (box_separated hν).apart t ht
  refine ⟨C / L ^ 2, by positivity, ?_⟩
  filter_upwards [hc, hb, probe_pos hν hS hp] with a ha hbound hpos x hx
  have hz : (probeUnit ν S p a).val * L ≤
      (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg a).val := by
    simp only [probeUnit, dite_eq_left hpos]
    rw [inv_mul_le_iff₀ hpos, mul_comm]
    exact ha.1
  rw [le_div_iff₀ (sq_pos_of_pos hL), mul_right_comm, ← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_pos (probeUnit ν S p a).property hL).le hz 2)
    ((Mesh.input_of_free hν).positive.twoPoint_nonneg x)).trans (hbound x hx)

/-- Compare the two actual probe units on the same sequence of indices.
This works even when the limit is not dilation invariant. -/
theorem ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    (hb : Vanishing b) (hr : 0 < r)
    (ht : Tendsto (fun j => (b j).val / (a j).val) atTop (𝓝 r)) :
    Tendsto (fun j => (probeUnit ν S p (a j)).val / (probeUnit ν S p (b j)).val) atTop
      (𝓝 (Orbit.gain p ⟨r, hr⟩ μ)) := by
  let u : ℕ → Spacing := fun j => ⟨(b j).val / (a j).val, div_pos (b j).property (a j).property⟩
  have hlim : Tendsto u atTop (𝓝 ⟨r, hr⟩) := tendsto_subtype_rng.mpr ht
  have he (j : ℕ) : Dilation.mesh (u j) (a j) = b j :=
    Subtype.ext (div_mul_cancel₀ _ (a j).property.ne')
  have h := (Orbit.moving_mesh hν hS hp ha hl hlim).2
  simp_rw [he] at h
  refine h.congr' ?_
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually (probe_pos hν hS hp),
    (Ratio.tendsto_atBot_of_vanishing hb).eventually (probe_pos hν hS hp)] with j hj hk
  simp only [probeUnit, dite_eq_left hj, dite_eq_left hk, inv_div_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
