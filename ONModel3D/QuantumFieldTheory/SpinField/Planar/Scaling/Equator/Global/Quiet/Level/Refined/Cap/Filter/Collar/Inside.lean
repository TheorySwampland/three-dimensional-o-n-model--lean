module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Result

/-! Dilation of a centered test places it in the disk of radius r. Its quarter vector scales by the same radial heat as in the unrestricted approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered.Collar

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

variable (S : Stage M D P Ω J C l p)
    (h : Heated M D P C (unitRadial J l p) m)
    (q : Reading (M (disc 1)) Ω J l p)

local notation "A₁" => M (disc 1)

include S

theorem shrink_into (hr : r ∈ Ioc (0:ℝ) 1) (X : Row.self A₁) :
    ∃ Y : Row.self A₁, Y.val ∈ M (disc r) ∧ ‖Y‖ ≤ ‖X‖ ∧
      Row.quarter q.disk.1 q.disk.2 Y = radial J l p r (Row.quarter q.disk.1 q.disk.2 X) := by
  let U := l (log r)
  let Y : Row.self A₁ := ⟨_,into S hr X.property.1,by rw [← map_star,X.property.2]⟩
  refine ⟨Y,?_,?_,shrink S.heats q hr X Y ?_⟩
  · have hY : Y.val ∈ conjugate U A₁ := mem_conjugate.mpr
      ((U.conjStarAlgEquiv.symm_apply_apply X.val).symm ▸ X.property.1)
    unfold U at hY
    rwa [S.dilate _ _ one_pos,Real.exp_log hr.1,mul_one] at hY
  · change ‖U.conjStarAlgEquiv X.val‖ ≤ ‖X.val‖
    refine (U.conjStarAlgEquiv X.val).opNorm_le_bound (norm_nonneg _) fun x => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.norm_map]
    exact (X.val.le_opNorm _).trans_eq (by rw [U.symm.norm_map])
  change U.conjStarAlgEquiv X.val Ω = U (X.val Ω)
  unfold U
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,flow_symm,S.fixed]

theorem centered_shrink (hr : r ∈ Ioc (0:ℝ) 1) (hr' : r ≤ 1/2)
    (X : Row.self A₁) (hX : ⟪Row.quarter q.disk.1 q.disk.2 X,Ω⟫_ℂ = 0) (a : ℝ) :
    ∃ Y : Row.self A₁, Y.val ∈ M (disc (1/2)) ∧ ⟪Row.quarter q.disk.1 q.disk.2 Y,Ω⟫_ℂ = 0 ∧
      ‖Y‖ ≤ ‖a‖ * ‖X‖ ∧ Row.quarter q.disk.1 q.disk.2 Y =
        a • radial J l p r (Row.quarter q.disk.1 q.disk.2 X) := by
  obtain ⟨Z,hZ,hz,he⟩ := shrink_into S q hr X
  refine ⟨a • Z,?_,?_,?_,by rw [map_smul,he]⟩
  · change a • Z.val ∈ M (disc (1/2))
    rw [← Complex.coe_smul]
    exact (M _).toStarSubalgebra.smul_mem (S.round.mono r _ hr.1 hr' hZ) _
  · rw [map_smul,he,← Complex.coe_smul,inner_smul_left,
      ← S.heats.radial_symmetric hr,vacuum S q hr,hX,mul_zero]
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered.Collar
end
