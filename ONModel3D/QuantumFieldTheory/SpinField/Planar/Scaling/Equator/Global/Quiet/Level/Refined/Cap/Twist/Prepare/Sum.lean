module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Space
import Mathlib.Tactic.Linarith

/-! Turn a finite linear combination of short unitary translates of a local vacuum vector into a single bounded local operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

open UniqueCFT.Modular (Cyclic unitary standard selfAdjoint_mem unitary_vacuum unitary_add)
open UniqueCFT.Geometry.Wedge (Motion)
variable (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
local notation "U" => unitary (standard u v)

theorem conjugate_le (W : Motion H) (X : H →L[ℂ] H) :
    ‖W.conjStarAlgEquiv X‖ ≤ ‖X‖ := by
  refine (W.conjStarAlgEquiv X).opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,W.norm_map]
  exact (X.le_opNorm _).trans_eq (by rw [W.symm.norm_map])

theorem transport (X : H →L[ℂ] H) (s : ℝ) :
    (U s).conjStarAlgEquiv X Ω = U s (X Ω) := by
  have he : (U s).symm Ω = Ω := unitary_vacuum u v (-s)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,he]

theorem finite (X : H →L[ℂ] H) {n : ℕ} {a : Fin n → ℂ} {s : Fin n → ℝ}
    (hs : ∀ i, |s i| ≤ 1) (ha : (∑ i, ‖a i‖) ≤ R)
    (hc : ∀ r : ℝ, |r| ≤ 1 → (U (t+r)).conjStarAlgEquiv X ∈ N) :
    ∃ Y ∈ N, ‖Y‖ ≤ R*‖X‖ ∧ Y Ω = U t (∑ i, a i • U (s i) (X Ω)) := by
  let V (i : Fin n) := (U (t+s i)).conjStarAlgEquiv X
  refine ⟨∑ i, a i • V i,?_,?_,?_⟩
  · exact N.toStarSubalgebra.toSubalgebra.sum_mem fun i _ =>
      N.toStarSubalgebra.smul_mem (hc _ (hs i)) _
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun i => ‖a i‖ * ‖X‖) fun i _ => ?_).trans ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (conjugate_le _ _) (norm_nonneg _)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  rw [_root_.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.smul_apply,map_smul]
  change a i • (U (t+s i)).conjStarAlgEquiv X Ω = _
  rw [transport,unitary_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare
end
