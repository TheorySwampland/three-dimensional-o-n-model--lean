module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup

/-! In a reflected pair, the first word lies at strictly negative
times and the second at strictly positive times. Each half retains
its original separation, including between the two kinds of labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reflectTime,
  timeReflectionN → reflectTimeN

theorem reflection_injective : Function.Injective (reflectTime 2) := by
  intro x y h
  funext i
  have hi := congrFun h i
  by_cases he : i = 0
  · subst i
    simpa [reflectTime] using hi
  · simpa [reflectTime,he] using hi

private theorem reflection_ne {x y : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) :
    reflectTime 2 x ≠ y := by
  intro h
  have he : -x 0 = y 0 := by simpa [reflectTime] using congrFun h 0
  exact (ne_of_lt ((neg_lt_zero.mpr hx).trans hy)) he

private theorem injective_halves {m n : ℕ} {x : Config 2 m} {y : Config 2 n}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hp : ∀ i, 0 < x i 0) (hq : ∀ j, 0 < y j 0) :
    Function.Injective (Fin.append (reflectTimeN 2 x) y) :=
  Fin.append_injective_iff.mpr ⟨reflection_injective.comp hx, hy,
    fun i j => reflection_ne (hp i) (hq j)⟩

theorem separated_meet {u v : Word} (hu : u.Positive) (hv : v.Positive) :
    (meetWord u v).Separated := by
  obtain ⟨ux,uy,uxy⟩ := Fin.append_injective_iff.mp hu.1
  obtain ⟨vx,vy,vxy⟩ := Fin.append_injective_iff.mp hv.1
  change Function.Injective (Fin.append (Fin.append (reflectTimeN 2 u.x) v.x)
    (Fin.append (reflectTimeN 2 u.y) v.y))
  refine Fin.append_injective_iff.mpr ⟨injective_halves ux vx hu.2.1 hv.2.1,
    injective_halves uy vy hu.2.2 hv.2.2, ?_⟩
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, reflectTimeN]
  exact ⟨fun i => ⟨fun j => reflection_injective.ne (uxy i j),
    fun j => reflection_ne (hu.2.1 i) (hv.2.2 j)⟩,
    fun i => ⟨fun j => (reflection_ne (hu.2.2 j) (hv.2.1 i)).symm, vxy i⟩⟩

theorem separated_spin {n : ℕ} {p : Fin n → Sign} {x : Config 2 n}
    (hx : Function.Injective x) : (spinWord p x).Separated :=
  Fin.append_injective_iff.mpr ⟨hx, fun {i} => Fin.elim0 i, fun _ j => Fin.elim0 j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
