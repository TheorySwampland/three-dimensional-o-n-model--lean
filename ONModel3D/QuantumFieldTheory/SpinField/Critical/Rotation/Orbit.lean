module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeLaw
public import NonzeroQFT.SpectralPacketFrame

/-! Space-time matrix coefficients on the coordinate reflection space.
The reflected increment changes the transverse sign and keeps positive time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Reconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinatePacketTransverse coordinatePacketTransverse_reflect
    coordinatePacketTransverse_at_normal)
open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev AxisOffset (i : Fin 3) :=
  offsets (coordinateFieldMirror i).reflect (half (coordinateFieldMirror i))

def orbitOffset (i : Fin 3) (t : ℝ) (y : Plane) : AxisOffset i :=
  displacement (axis_forward i) (max t 0 • axis i + coordinatePacketTransverse i y) (by
    rw [(axis_forward i).level_add,(axis_forward i).level_smul]
    change 0 ≤ max t 0 * axis i i + coordinatePacketTransverse i y i
    rw [coordinatePacketTransverse_at_normal]
    simp [axis])

theorem orbitOffset_val (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) (y : Plane) :
    (orbitOffset i t y).val = t • axis i + coordinatePacketTransverse i y := by
  change max t 0 • axis i + coordinatePacketTransverse i y = _
  rw [max_eq_left ht]

theorem continuous_orbitOffset (i : Fin 3) :
    Continuous (fun w : ℝ × Plane => orbitOffset i w.1 w.2) := by
  let f (w : ℝ × Plane) := max w.1 0 • axis i + coordinatePacketTransverse i w.2
  have hf : Continuous f := by unfold f; fun_prop
  exact hf.subtype_mk (fun w => (orbitOffset i w.1 w.2).property)

variable {N : ℕ+} {M : MomentFamily N} {i : Fin 3}
  (h : Reflected M (coordinateFieldMirror i))

def orbit (t : ℝ) (y : Plane) := h.translate (orbitOffset i t y)

def coefficient (x : h.gram.Space) (t : ℝ) (y : Plane) : ℂ := ⟪x,orbit h t y x⟫_ℂ

theorem continuous_coefficient (x : h.gram.Space) :
    Continuous (fun w : ℝ × Plane => coefficient h x w.1 w.2) := by
  have hc : Continuous (fun w : ℝ × Plane => orbit h w.1 w.2 x) := by
    simpa only [orbit,Function.comp_def] using
      (h.continuous_translate x).comp (continuous_orbitOffset i)
  exact continuous_const.inner hc

theorem norm_coefficient (x : h.gram.Space) (t : ℝ) (y : Plane) :
    ‖coefficient h x t y‖ ≤ ‖x‖ * ‖x‖ :=
  (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left (h.translate_contraction _ x) (norm_nonneg _))

theorem orbit_adjoint_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y z : Plane) :
    h.adjointOffset (orbitOffset i s y) + orbitOffset i t z = orbitOffset i (s+t) (z-y) := by
  apply Subtype.ext
  change -(coordinateFieldMirror i).reflect (orbitOffset i s y).val +
    (orbitOffset i t z).val = (orbitOffset i (s+t) (z-y)).val
  rw [orbitOffset_val i hs,orbitOffset_val i ht,orbitOffset_val i (add_nonneg hs ht),
    map_add,map_smul,(axis_forward i).reflected,coordinatePacketTransverse_reflect,
    smul_neg,add_smul,map_sub]
  abel

theorem orbit_gram (x : h.gram.Space) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y z : Plane) :
    ⟪orbit h s y x,orbit h t z x⟫_ℂ = coefficient h x (s+t) (z-y) := by
  rw [orbit,orbit,h.translate_adjoint,← h.translate_add,orbit_adjoint_add h hs ht]
  rfl

theorem timeAt_orbit (x : h.gram.Space) (t : ℝ) (y : Plane) :
    timeAt h (normal (axis_forward i)) t (orbit h 0 y x) = orbit h t y x := by
  rw [timeAt,ReflectedSpace.time,orbit,← h.translate_add,orbit]
  have he : (normal (axis_forward i)).displacement (max t 0) (le_max_right _ _) +
      orbitOffset i 0 y = orbitOffset i t y := by
    apply Subtype.ext
    change max t 0 • axis i + (orbitOffset i 0 y).val =
      max t 0 • axis i + coordinatePacketTransverse i y
    rw [orbitOffset_val i le_rfl,zero_smul,zero_add]
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
