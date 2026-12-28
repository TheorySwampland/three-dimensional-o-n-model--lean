module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Hit
import Mathlib.Tactic.FieldSimp

/-! A change between two dyadic levels in the same row has the
actual axial value at the target level as its multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open Reheat (profile zoomMesh zoomUnit)
open Infrared (zoom)
open Decay.Flat (mesh mesh_val)
open scoped Topology

variable {β : Band} {i j : ℕ} {r D c : ℝ}

def rateAt (β : Band) (i j : ℕ) := (rowUnit β (mesh i)).val^2 * g β j

theorem rateAt_pos (β : Band) (i j : ℕ) : 0 < rateAt β i j :=
  mul_pos (sq_pos_of_pos (rowUnit β (mesh i)).property)
    (free_axial_pos (in_band β.property).1 _)

theorem rateAt_one (hd : Density D c) (hw : (2:ℝ)^i * m β ≤ D) :
    c ≤ rateAt β i i := by
  have h : c * Collision.Fusion.A (XY.freeState β) (2^i) ≤ g β i :=
    hd β β.property (2^i) (one_le_pow₀ one_le_two)
      (by simpa only [Nat.cast_pow, Nat.cast_two] using hw)
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (rowUnit β (mesh i)).val)
  rwa [mul_left_comm, rowUnit_eq, mul_one] at hh

theorem rateAt_lower (hd : Density D c) (hc : 0 < c) (hr : 0 < r)
    (hi : (2:ℝ)^i * m β ≤ D) (hj : (2:ℝ)^j * m β ≤ D)
    (he : (2:ℝ)^j = r * 2^i) : min c (c/r^3) ≤ rateAt β i j := by
  rcases le_total j i with h|h
  · exact (min_le_left ..).trans ((rateAt_one hd hi).trans (mul_le_mul_of_nonneg_left
      ((free_regular (in_band β.property)).axial_antitone (Nat.pow_le_pow_right (by decide) h))
      (sq_nonneg _)))
  have hh : Collision.Fusion.A (XY.freeState β) (2^i) ≤
      r^3 * Collision.Fusion.A (XY.freeState β) (2^j) := by
    rw [Collision.Fusion.A, Collision.Fusion.A, Nat.cast_pow, Nat.cast_pow, Nat.cast_two, he, mul_pow]
    field_simp
    exact mono (in_band β.property) (Nat.pow_le_pow_right (by decide) h)
  have hl : c * Collision.Fusion.A (XY.freeState β) (2^j) ≤ g β j :=
    hd β β.property (2^j) (one_le_pow₀ one_le_two)
      (by simpa only [Nat.cast_pow, Nat.cast_two] using hj)
  refine (min_le_right ..).trans ((div_le_iff₀ (pow_pos hr 3)).mpr ?_)
  calc
    c = c * ((rowUnit β (mesh i)).val ^ 2 * Collision.Fusion.A (XY.freeState β) (2^i)) := by
      rw [rowUnit_eq, mul_one]
    _ ≤ c * ((rowUnit β (mesh i)).val ^ 2 * (r^3 * Collision.Fusion.A (XY.freeState β) (2^j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) hc.le
    _ = (rowUnit β (mesh i)).val ^ 2 * (c * Collision.Fusion.A (XY.freeState β) (2^j)) * r^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) (by positivity)

theorem rateAt_limit {b : ℕ → Band} {u v : ℕ → ℕ} {P : FieldLaw 2}
    (hu : Tendsto u atTop atTop) (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hr : 0 < r) (he : ∀ᶠ i in atTop, (2:ℝ)^(v i) = r * 2^(u i)) :
    Tendsto (fun i => rateAt (b i) (u i) (v i)) atTop (𝓝 (profile P r)) := by
  have hx : (Pi.single 0 r : QFTInfra.Foundation.Point 2) ≠ 0 := fun hf =>
    hr.ne' (by simpa using congrFun hf 0)
  refine point_limit hu hl hx (Reheat.position_axis (a := fun i => mesh (u i))
    (y := fun i => 2^(v i)) ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with i hi
  rw [mesh_val, Nat.cast_pow, Nat.cast_two, hi, mul_comm r, inv_mul_cancel_left₀ (by positivity)]

/-- Normalize a lattice field by the physical axial value at unit distance. -/
def axisField (β : Band) (j : ℕ) : FieldLaw 2 :=
  (row β j).map (fun ω => (Real.sqrt (rateAt β j j))⁻¹ • ω)

private theorem transport (β : Band) (i j : ℕ) (hr : 0 < r)
    (he : (2:ℝ)^j = r * 2^i) :
    zoom (row β i) (fun _ => rateAt β i j) r = axisField β j := by
  let S : LatticeFamily := latticeField (fun _ => ⟨1,zero_lt_one⟩)
  have hs : IsRawField S := isLatticeField _
  have hl (k : ℕ) : row β k = law (XY.freeState β) S (rowUnit β) (mesh k) := by
    change (XY.freeState β).map (latticeField (rowUnit β) (mesh k)) = _
    rw [← (lattice_scaled hs (rowUnit β)).eq_latticeField]
    rfl
  have hu (k : ℕ) : (zoomUnit (rowUnit β (mesh k)) (rateAt_pos β k j)).val =
      (Real.sqrt (g β j))⁻¹ := by
    have hz := (rowUnit β (mesh k)).property
    change (Real.sqrt (rateAt β k j))⁻¹ * (rowUnit β (mesh k)).val = _
    rw [rateAt, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le, mul_inv]
    rw [mul_comm _ (Real.sqrt (g β j))⁻¹, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one]
  have hx : zoomMesh r hr (mesh i) = mesh j := by
    apply Subtype.ext
    simp only [zoomMesh, Dilation.mesh, mesh_val, he, mul_inv]
  rw [hl i, Reheat.zoom_law _ hs _ _ hr (rateAt_pos β i j), hx, axisField, hl j]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [law, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable ((lattice_scaled hs (rowUnit β)) _).1]
  refine congrArg (fun f => (XY.freeState β).toMeasure.map f) ?_
  funext σ
  simp only [Function.comp_apply, smul_smul]
  rw [hu, ← hu j]
  rfl

theorem axisField_eq (β : Band) (i j : ℕ) (hr : 0 < r)
    (he : (2:ℝ)^j = r * 2^i) :
    axisField β j = zoom (row β i) (fun _ => rateAt β i j) r :=
  (transport β i j hr he).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
