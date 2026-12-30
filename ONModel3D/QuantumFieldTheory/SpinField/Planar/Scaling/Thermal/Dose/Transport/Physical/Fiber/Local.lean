module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Core
import Mathlib.Tactic.Abel

/-! Testing commutation on the real exterior suffices for membership of the
complex extension in the disk. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


open Thermal.Exclusion.Detection.Positive.Cross

variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

/-- The operators of the real fiber represented by members of a complex algebra. -/
@[expose] def localized (A : VonNeumannAlgebra H) : Set ((F).E →L[ℝ] (F).E) :=
  {X | ∃ Y ∈ A, ∀ x, V (X x) = Y (V x)}

theorem covered_real {X : (F).E →L[ℝ] (F).E} {Y : H →L[ℂ] H}
    (he : ∀ x, V (X x) = Y (V x)) : C.push Y = Y := by
  refine value_ext h I hI fun x => ?_
  rw [C.push_apply,value_real,← he,value_real]

omit [CompleteSpace H] in
theorem real_of_push {Y : H →L[ℂ] H} (he : C.push Y = Y) (x : H) :
    C.act (Y x) = Y (C.act x) := by
  have ht := DFunLike.congr_fun he (C.act x)
  rwa [C.push_apply,C.twice] at ht

theorem commute_real {A : VonNeumannAlgebra H} (ha : ∀ Y ∈ A, C.push Y ∈ A)
    {X : (F).E →L[ℝ] (F).E} {B : H →L[ℂ] H} (hb : ∀ x, V (X x) = B (V x))
    (hc : ∀ Y ∈ localized h I hI A, ∀ x, X (Y x) = Y (X x)) : B ∈ A.commutant := by
  have hh (Y : H →L[ℂ] H) (hy : Y ∈ A) (he : C.push Y = Y) : Commute Y B := by
    let T := lift h I hI Y (real_of_push he)
    have hz : T ∈ localized h I hI A := ⟨Y,hy,value_lift h I hI Y (real_of_push he)⟩
    refine value_ext h I hI (A := Y * B) (B := B * Y) fun x => ?_
    have ht := congrArg (V) (hc T hz x).symm
    unfold T at ht
    rw [value_lift,hb,hb,value_lift] at ht
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    exact ht
  have hr (Y : H →L[ℂ] H) (hy : Y ∈ A) : Commute (Y + C.push Y) B :=
    hh _ (add_mem hy (ha Y hy)) (by rw [C.push_add,C.push_twice,add_comm])
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hy => ?_
  have hi := (hr (Complex.I • Y) (A.toStarSubalgebra.smul_mem hy _)).eq
  rw [C.push_smul,Complex.conj_I,neg_smul,← sub_eq_add_neg,← smul_sub,smul_mul_assoc,mul_smul_comm] at hi
  have hd : Commute (Y - C.push Y) B := smul_right_injective _ Complex.I_ne_zero hi
  have hu := ((hr Y hy).add_left hd).eq
  rw [show Y + C.push Y + (Y - C.push Y) = (2:ℂ) • Y by rw [two_smul]; abel,
    smul_mul_assoc,mul_smul_comm] at hu
  exact smul_right_injective _ (two_ne_zero' ℂ) hu

theorem localized_of_disk {A : VonNeumannAlgebra H} (ha : C.image A = A)
    {X : (F).E →L[ℝ] (F).E} (hx : Block.OnDisk F (localized h I hI A.commutant) X) :
    X ∈ localized h I hI A := by
  have hp {Y : H →L[ℂ] H} (hy : Y ∈ A) : C.push Y ∈ A := by
    have hz := C.push_mem_image hy
    rwa [ha] at hz
  have hc (Y) (hy : Y ∈ A.commutant) : C.push Y ∈ A.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun T ht => ?_
    have hi := C.push_commute (VonNeumannAlgebra.mem_commutant_iff.mp hy _ (hp ht))
    rwa [C.push_twice] at hi
  obtain ⟨B,hb⟩ := scalar_extension h I hI X
  refine ⟨B,?_,hb⟩
  have he := commute_real h I hI hc hb hx.2.2
  rwa [VonNeumannAlgebra.commutant_commutant] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
