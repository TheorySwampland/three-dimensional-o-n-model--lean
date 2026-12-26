module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion

/-! Translate the reflection plane together with the tests. This gives
positivity at arbitrary real times from the lattice plane at time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror

open Critical QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (shiftProbe shiftProbe_apply coordinateFieldMirror)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ t : ℝ}
  {f : RealTest} {W : Word} {L : Packet}

theorem point_involutive (t : ℝ) : Function.Involutive (point t) := by
  intro x
  funext i
  rw [point_apply, point_apply]
  split
  · exact sub_sub_cancel _ _
  · rfl

theorem reflect_involutive (t : ℝ) : Function.Involutive (reflect t) := by
  intro f
  apply SchwartzMap.ext
  intro x
  rw [reflect_apply, reflect_apply, point_involutive t x]

theorem window_reflect (hf : Window f) (t : ℝ) : Window (reflect t f) :=
  ⟨(hf.1.comp_homeomorph (coordinateFieldMirror 0).reflect.toHomeomorph).comp_homeomorph
    (Homeomorph.subRight (Pi.single 0 (2*t))), fun _ => hf.2 _⟩

theorem reflect_shift (t : ℝ) (a : Point 2) (f : RealTest) :
    reflect (t + a 0) (shiftProbe a f) = shiftProbe a (reflect t f) := by
  apply SchwartzMap.ext
  intro x
  rw [reflect_apply, shiftProbe_apply, shiftProbe_apply, reflect_apply]
  congr 1
  funext i
  rw [Pi.sub_apply, point_apply, point_apply, Pi.sub_apply]
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    ring
  · simp [hi]

theorem Above.shift (hf : Above t f) (a : Point 2) :
    Above (t + a 0) (shiftProbe a f) := by
  refine ⟨⟨hf.1.1.comp_homeomorph (Homeomorph.subRight a), fun _ => hf.1.2 _⟩, ?_⟩
  intro x hx
  exact (lt_sub_iff_add_lt.mp (hf.2 (x-a) hx))

def shift (a : Point 2) (W : Word) : Word :=
  (W.1.map (shiftProbe a), W.2.map (shiftProbe a))

theorem Supported.shift (hW : Supported t W) (a : Point 2) :
    Supported (t + a 0) (shift a W) :=
  ⟨List.forall_mem_map.mpr fun f hf => (hW.1 f hf).shift a,
    List.forall_mem_map.mpr fun f hf => (hW.2 f hf).shift a⟩

theorem form_shift (h : Input ν S z μ Δ) (a : Point 2) (t : ℝ) (W V : Word) :
    form μ (t + a 0) (shift a W) (shift a V) = form μ t W V := by
  have he := h.moment_translate a (W.2.map (reflect t) ++ V.1) (W.1.map (reflect t) ++ V.2)
  simpa only [form, shift, List.map_append, List.map_map, Function.comp_def, reflect_shift]
    using congrArg Complex.re he

def translate (a : Point 2) (L : Packet) : Packet :=
  L.map fun p => (p.1, shift a p.2)

theorem Valid.translate (hL : Valid t L) (a : Point 2) :
    Valid (t + a 0) (translate a L) :=
  List.forall_mem_map.mpr fun p hp => (hL p hp).shift a

theorem pairing_translate (h : Input ν S z μ Δ) (a : Point 2) (t : ℝ) (L R : Packet) :
    pairing μ (t + a 0) (translate a L) (translate a R) = pairing μ t L R := by
  simp only [pairing, translate, List.map_map, Function.comp_def, form_shift h]

theorem nonneg (h : Input ν S z μ Δ) (hL : Valid t L) :
    0 ≤ pairing μ t L L := by
  let a : Point 2 := Pi.single 0 (-t)
  have ha : t + a 0 = 0 := by simp [a]
  rw [← pairing_translate h a, ha]
  exact zero_nonneg h (ha ▸ hL.translate a)

theorem pairing_symm (h : Input ν S z μ Δ) (t : ℝ) (L R : Packet) :
    pairing μ t L R = pairing μ t R L := by
  let a : Point 2 := Pi.single 0 (-t)
  have ha : t + a 0 = 0 := by simp [a]
  rw [← pairing_translate h a t L R, ← pairing_translate h a t R L, ha, zero_symm h]

theorem form_symm (h : Input ν S z μ Δ) (t : ℝ) (W V : Word) :
    form μ t W V = form μ t V W := by
  simpa [pairing] using pairing_symm h t [(1,W)] [(1,V)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror
end
