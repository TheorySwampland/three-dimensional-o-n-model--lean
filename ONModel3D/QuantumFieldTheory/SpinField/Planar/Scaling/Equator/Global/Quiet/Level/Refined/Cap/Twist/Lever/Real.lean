module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Gain
import Mathlib.Tactic.Linarith

/-! The real part of an arbitrary test can be used after
restriction. Modular conjugation commutes with restriction, so
passing to this real part does not enlarge the centered norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Filtered (real)
open scoped InnerProductSpace ComplexConjugate Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x y z w : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {hi : D ≤ B} {a c : ℝ}

local notation "J" => modularConjugation (standard u v)
local notation "L" => Nest.restrict hi r t u v
local notation "C" => Scalar.center Ω U

theorem reflected (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (x : H) :
    Nest.restrict hi r t u v (polar (standard u v) x) =
      polar (standard r t) (Nest.restrict hi r t u v x) := by
  refine Nest.unique (r := r) (t := t) fun Y hy => ?_
  rw [← Nest.read hi r t u v _ Y hy,Mark.dual u v _ (hi hy),Mark.dual r t _ hy,
    ← inner_conj_symm,Nest.read hi r t u v _ _ (star_mem hy),inner_conj_symm]

theorem real_bound (hb : conjugate U B = B) (hd : conjugate U D = D)
    (hf : U Ω = Ω) (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (z : H) :
    ‖Nest.restrict hi r t u v
      (C (real (modularConjugation (standard u v)) z))‖ ≤ ‖Nest.restrict hi r t u v (C z)‖ := by
  rw [Nest.center hi r t u v hb hd hf,Nest.center hi r t u v hb hd hf,
    real,map_smul,map_add]
  change ‖C ((2:ℂ)⁻¹ • (Nest.restrict hi r t u v z +
    Nest.restrict hi r t u v (polar (standard u v) z)))‖ ≤ _
  rw [reflected,map_smul,map_add,norm_smul,norm_inv,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
  rw [Mark.reflected r t hd hf]
  linarith

omit [CompleteSpace H] in
theorem center_bound (hΩ : ‖Ω‖ = 1) (U : Motion H) (z : H) :
    ‖Scalar.center Ω U z‖ ≤ 2*‖z‖ := by
  have he := norm_inner_le_norm (𝕜 := ℂ) Ω z
  rw [hΩ,one_mul] at he
  rw [Scalar.center_apply]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,hΩ,mul_one,norm_inv,Complex.norm_ofNat]
  linarith only [he,norm_add_le z (U z),U.norm_map z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
