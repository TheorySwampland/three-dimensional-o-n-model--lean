module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Keep

/-! In dilated coordinates a unit disk operator acts in the disk
of the required radius. The vacuum and the order are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale

open UniqueCFT.Geometry.Wedge (Flow Motion mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical
  (Stage Heated Geometric unitRadial disc fiber value value_positive motion spread value_spread localized)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {m : H →L[ℂ] H}
    (s : Stage M D P Ω J C l p) (h : Heated M D P C (unitRadial J l p) m)
    (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI
local notation "L" => motion s h I hI

theorem positive (g : Geometric D J C l) (b : ℝ) :
    ∀ x ∈ (F).positive, (L).L b x ∈ (F).positive := by
  intro x hx
  apply (value_positive h I hI _).mpr
  change V (spread s h I hI b x) ∈ P
  rw [value_spread]
  exact s.scale_keeps g _ ((value_positive h I hI _).mp hx)

theorem vacuum {o : (F).E} (ho : V o = Ω) (b : ℝ) : V ((L).L b o) = Ω := by
  change V (spread s h I hI b o) = Ω
  rw [value_spread,ho,s.fixed]

theorem disk {b : ℝ} (hb : 0 < b) {T : (F).E →L[ℝ] (F).E}
    (hT : T ∈ localized h I hI (M (disc 1))) :
    ∃ B ∈ M (Metric.ball 0 b), ∀ x, V ((L).L b (T x)) = B (V ((L).L b x)) := by
  obtain ⟨A,hA,ha⟩ := hT
  let U := l (Real.log b)
  refine ⟨U.conjStarAlgEquiv A,?_,fun x => ?_⟩
  · have he := s.dilate (Real.log b) 1 one_pos
    rw [Real.exp_log hb,mul_one] at he
    change U.conjStarAlgEquiv A ∈ M (disc b)
    rw [← he,mem_conjugate]
    rw [show (l (Real.log b)).conjStarAlgEquiv.symm (U.conjStarAlgEquiv A) = A from
      U.conjStarAlgEquiv.symm_apply_apply A]
    exact hA
  change V (spread s h I hI b (T x)) = U.conjStarAlgEquiv A (V (spread s h I hI b x))
  rw [value_spread,value_spread,ha]
  change U (A (V x)) = U.conjStarAlgEquiv A (U (V x))
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale
end
