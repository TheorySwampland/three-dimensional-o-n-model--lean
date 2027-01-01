module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Result

/-! An inversion converts the shrunken algebra into the exterior of the reciprocal disk. The two self-adjoint tests have exactly the same quarter vector. -/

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

theorem image (B : ℝ → VonNeumannAlgebra H) (J : Conjugation H) (l : Flow (Motion H))
    (h₀ : J.image (B 1) = (B 1).commutant)
    (hd : ∀ t, conjugate (l t) (B 1) = B (exp t * 1))
    (hf : ∀ t x, J.act (l t x) = l (-t) (J.act x)) (hr : 0 < r) :
    J.image (B r) = (B r⁻¹).commutant := by
  have h₁ : B r = conjugate (l (log r)) (B 1) := by
    rw [hd,mul_one,Real.exp_log hr]
  have h₂ : (B r⁻¹).commutant = conjugate (l (-log r)) (J.image (B 1)) := by
    rw [h₀,← conjugate_commutant,hd,mul_one,
      Real.exp_neg,Real.exp_log hr]
  rw [h₁,h₂]
  apply VonNeumannAlgebra.ext
  intro X
  rw [J.mem_image,mem_conjugate,mem_conjugate,J.mem_image]
  refine iff_of_eq (congrArg (· ∈ B 1) (ContinuousLinearMap.ext fun x => ?_))
  change (l (log r)).symm (J.act (X (J.act (l (log r) x)))) =
    J.act ((l (-log r)).symm (X (l (-log r) (J.act x))))
  rw [flow_symm,flow_symm,neg_neg,hf,hf]

include S in
theorem mirror (X : Row.self A₁) (hx : X.val ∈ M (disc (1/2))) :
    ∃ Y : Row.self (A₁).commutant,
      Y.val ∈ (M (disc 2)).commutant ∧ Y.val = J.push X.val ∧
      ‖Y‖ ≤ ‖X‖ ∧ Row.opposite q.disk.1 q.disk.2 Y = Row.quarter q.disk.1 q.disk.2 X ∧
      expect Ω Y.val = ⟪Row.quarter q.disk.1 q.disk.2 X,Ω⟫_ℂ := by
  have w : Cyclic (A₁).commutant.commutant Ω := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact q.disk.1
  obtain ⟨Y,he,hy⟩ := Pass.change_side q.disk.1 q.disk.2 w X
  have hm : J.push X.val ∈ (A₁).commutant := by
    rw [← S.inside]
    exact J.push_mem_image X.property.1
  have hY : Y.val = J.push X.val := by
    refine UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.ext q.disk.1 Y.property.1 hm (fun A _ => ?_)
    rw [he,J.push_apply,S.fixed_flip,q.flip]
  have hh := J.push_mem_image hx
  have hi := image (fun a => M (disc a)) J l S.inside
    (fun t => S.dilate t 1 one_pos) S.flip_scale (half_pos one_pos)
  rw [show ((1:ℝ)/2)⁻¹ = 2 by norm_num] at hi
  rw [hi] at hh
  refine ⟨Y,hY.symm ▸ hh,hY,?_,hy,?_⟩
  · change ‖Y.val‖ ≤ ‖X.val‖
    rw [hY]
    exact J.push_norm_le _
  rw [← hy]
  exact Quarter.vacuum_pair q.disk.2 w Y.property.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered.Collar
end
