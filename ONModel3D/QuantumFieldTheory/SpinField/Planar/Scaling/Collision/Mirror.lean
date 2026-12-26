module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Shift
import Mathlib.Algebra.QuadraticDiscriminant

/-! Reflection Cauchy inequalities for real linear combinations of
magnetic words. The quadratic discriminant argument also covers null
vectors of the reflection form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ t : ℝ}
  {U V W : Word} {L M R : Packet}

def scale (c : ℝ) (L : Packet) : Packet := L.map fun p => (c * p.1, p.2)

theorem Valid.scale (hL : Valid t L) (c : ℝ) : Valid t (scale c L) :=
  List.forall_mem_map.mpr fun p hp => hL p hp

theorem Valid.append (hL : Valid t L) (hR : Valid t R) : Valid t (L ++ R) :=
  List.forall_mem_append.mpr ⟨hL,hR⟩

theorem Supported.single (hW : Supported t W) (c : ℝ) : Valid t [(c,W)] := by
  simpa only [Valid, List.forall_mem_singleton] using hW

theorem pairing_append_left (μ : FieldLaw 2) (t : ℝ) (L M R : Packet) :
    pairing μ t (L ++ M) R = pairing μ t L R + pairing μ t M R := by
  simp only [pairing, List.map_append, List.sum_append]

theorem pairing_append_right (μ : FieldLaw 2) (t : ℝ) (L M R : Packet) :
    pairing μ t L (M ++ R) = pairing μ t L M + pairing μ t L R := by
  simp only [pairing, List.map_append, List.sum_append, List.sum_map_add]

theorem pairing_scale_left (μ : FieldLaw 2) (t c : ℝ) (L R : Packet) :
    pairing μ t (scale c L) R = c * pairing μ t L R := by
  unfold pairing scale
  rw [List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun p _ => ?_
  rw [Function.comp_apply, ← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left fun q _ => by simp only [mul_assoc]

theorem pairing_scale_right (μ : FieldLaw 2) (t c : ℝ) (L R : Packet) :
    pairing μ t L (scale c R) = c * pairing μ t L R := by
  unfold pairing scale
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun p _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left fun q _ => by dsimp only [Function.comp_apply]; ring

theorem cauchy (h : Input ν S z μ Δ) (hL : Valid t L) (hR : Valid t R) :
    pairing μ t L R ^ 2 ≤ pairing μ t L L * pairing μ t R R := by
  have hq (c : ℝ) : 0 ≤ pairing μ t L L * (c*c) +
      (2 * pairing μ t L R) * c + pairing μ t R R := by
    refine (nonneg h ((hL.scale c).append hR)).trans_eq ?_
    rw [pairing_append_left, pairing_append_right, pairing_append_right,
      pairing_scale_left, pairing_scale_left, pairing_scale_right, pairing_scale_right,
      pairing_symm h t R L]
    ring
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

/-- Control a packet difference by its squared reflection norm. -/
theorem pairing_difference_cauchy (h : Input ν S z μ Δ)
    (hL : Valid t L) (hM : Valid t M) (hR : Valid t R) :
    (pairing μ t L R - pairing μ t M R)^2 ≤
      (pairing μ t L L + pairing μ t M M - 2 * pairing μ t L M) * pairing μ t R R := by
  have hd := cauchy h (hL.append (hM.scale (-1))) hR
  simp only [pairing_append_left, pairing_append_right, pairing_scale_left, pairing_scale_right,
    pairing_symm h t M L] at hd
  convert hd using 1 <;> ring

theorem form_nonneg (h : Input ν S z μ Δ) (hW : Supported t W) : 0 ≤ form μ t W W := by
  simpa [pairing] using nonneg h (hW.single 1)

theorem form_cauchy (h : Input ν S z μ Δ) (hU : Supported t U) (hV : Supported t V) :
    form μ t U V ^ 2 ≤ form μ t U U * form μ t V V := by
  simpa [pairing] using cauchy h (hU.single 1) (hV.single 1)

theorem difference_nonneg (h : Input ν S z μ Δ) (hU : Supported t U) (hV : Supported t V) :
    0 ≤ form μ t U U + form μ t V V - 2 * form μ t U V := by
  have hd := nonneg h ((hU.single 1).append (hV.single (-1)))
  simp only [pairing, List.singleton_append, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, form_symm h t V U] at hd
  linarith only [hd]

theorem difference_cauchy (h : Input ν S z μ Δ)
    (hU : Supported t U) (hV : Supported t V) (hW : Supported t W) :
    (form μ t U W - form μ t V W)^2 ≤
      (form μ t U U + form μ t V V - 2 * form μ t U V) * form μ t W W := by
  simpa [pairing] using pairing_difference_cauchy h (hU.single 1) (hV.single 1) (hW.single 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror
end
