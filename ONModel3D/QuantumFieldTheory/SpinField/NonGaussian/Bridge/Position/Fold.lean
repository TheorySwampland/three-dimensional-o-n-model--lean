module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Expansion

/-! The two-angle substitution for a symmetric finite set. Negative
heights denote the chosen side and zero height denotes the fixed set.
Unused coordinates of the two uniform products are integrated out.
The zeroth coordinate of the second product serves as a common phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position

open MeasureTheory StatisticalMechanics.PhaseDiagram XY

structure Fold (I : Type) where
  mirror : I → I
  level : I → ℤ
  involutive : Function.Involutive mirror
  flip : ∀ u, level (mirror u) = -level u
  fixed : ∀ u, level u = 0 → mirror u = u

namespace Fold

variable {I : Type} (F : Fold I)

/-- The representative on the chosen side, including the fixed set. -/
def rep (u : I) : I := if 0 < F.level u then F.mirror u else u

/-- All fixed vertices have the same angle in the difference variable. -/
def pin (u : I) : Option I := if F.level u = 0 then none else some (F.rep u)

abbrev Pair (I : Type) := Angles (Option I)

def center (z : Pair I) (u : I) : Circle := z.1 (some (F.rep u))

def offset (z : Pair I) (u : I) : Circle := z.2 (F.pin u) / z.2 none

def phase (z : Pair I) (u : I) : Circle :=
  if 0 < F.level u then (F.offset z u)⁻¹ else F.offset z u

def angles : Pair I →* (I → Circle) where
  toFun z u := F.center z u * F.phase z u
  map_one' := by
    funext u
    simp [center,phase,offset]
  map_mul' := by
    intro z w
    funext u
    simp only [center,phase,offset,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,mul_div_mul_comm]
    split
    · rw [mul_inv]
      ac_rfl
    · ac_rfl

theorem angles_apply (z : Pair I) (u : I) :
    F.angles z u = F.center z u * F.phase z u := rfl

@[simp] theorem rep_mirror (u : I) : F.rep (F.mirror u) = F.rep u := by
  rw [rep,rep,F.flip,F.involutive u]
  split
  · split
    · omega
    · rfl
  · split
    · rfl
    · exact F.fixed u (by omega)

@[simp] theorem pin_mirror (u : I) : F.pin (F.mirror u) = F.pin u := by
  simp only [pin,F.flip,neg_eq_zero,F.rep_mirror]

@[simp] theorem center_mirror (z : Pair I) (u : I) :
    F.center z (F.mirror u) = F.center z u := by simp [center]

@[simp] theorem offset_mirror (z : Pair I) (u : I) :
    F.offset z (F.mirror u) = F.offset z u := by simp [offset]

theorem offset_fixed (z : Pair I) {u : I} (h : F.level u = 0) :
    F.offset z u = 1 := by simp [offset,pin,h]

@[simp] theorem phase_mirror (z : Pair I) (u : I) :
    F.phase z (F.mirror u) = (F.phase z u)⁻¹ := by
  rw [phase,F.flip,F.offset_mirror,phase]
  rcases lt_trichotomy (F.level u) 0 with h | h | h
  · rw [ite_eq_left (by omega),ite_eq_right (by omega)]
  · simp [h,F.offset_fixed z h]
  · rw [ite_eq_right (by omega),ite_eq_left h,inv_inv]

theorem phase_near (z : Pair I) {u : I} (h : F.level u ≤ 0) :
    F.phase z u = F.offset z u := ite_eq_right (not_lt.mpr h)

theorem phase_far (z : Pair I) {u : I} (h : 0 ≤ F.level u) :
    F.phase z u = (F.offset z u)⁻¹ := by
  rcases h.eq_or_lt with h | h
  · simp [phase,h.symm,F.offset_fixed z h.symm]
  · exact ite_eq_left h

theorem continuous_angles : Continuous F.angles := by
  apply continuous_pi
  intro u
  have hc : Continuous fun z => F.center z u := (continuous_apply _).comp continuous_fst
  have hd : Continuous fun z => F.offset z u :=
    ((continuous_apply _).comp continuous_snd).div' ((continuous_apply _).comp continuous_snd)
  simp only [angles_apply]
  apply hc.mul
  by_cases h : 0 < F.level u
  · simpa only [phase,ite_eq_left h] using! hd.inv
  · simpa only [phase,ite_eq_right h] using hd

theorem angles_surjective : Function.Surjective F.angles := by
  intro z
  obtain ⟨⟨a,b⟩,h⟩ := doubleAngles_surjective I (z ∘ F.mirror,z)
  have hs (i : I) : a i / b i = z (F.mirror i) := congrFun (congrArg Prod.fst h) i
  have ht (i : I) : a i * b i = z i := congrFun (congrArg Prod.snd h) i
  let A : Option I → Circle := fun
    | none => 1
    | some i => if F.level i = 0 then z i else a i
  let B : Option I → Circle := fun
    | none => 1
    | some i => b i
  refine ⟨(A,B),?_⟩
  funext i
  rw [angles_apply]
  rcases lt_trichotomy (F.level i) 0 with hi | hi | hi
  · rw [F.phase_near _ hi.le]
    simp only [center,offset,rep,pin,ite_eq_right hi.ne,ite_eq_right hi.not_gt,A,B,div_one]
    exact ht i
  · rw [F.phase_near _ hi.le,F.offset_fixed _ hi]
    simp [center,rep,hi,A]
  · rw [F.phase_far _ hi.le]
    simp only [center,offset,rep,pin,ite_eq_right hi.ne',ite_eq_left hi,A,B,div_one,
      F.flip,neg_eq_zero,← div_eq_mul_inv,hs,F.involutive i]

variable [Fintype I]

abbrev law (I : Type) [Fintype I] : Measure (Pair I) :=
  (product (Option I)).prod (product (Option I))

theorem angles_preserving : MeasurePreserving F.angles (law I) (product I) :=
  MonoidHom.measurePreserving F.continuous_angles F.angles_surjective (by simp)

theorem integral_angles {f : (I → Circle) → ℝ} (hf : Continuous f) :
    (∫ z, f (F.angles z) ∂law I) = ∫ z, f z ∂product I := by
  rw [← integral_map F.angles_preserving.aemeasurable hf.aestronglyMeasurable,
    F.angles_preserving.map_eq]

end Fold

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position
end
