module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Link
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Insert the odd sector into the full spaces, restoring the
physical scale at each level. Only indices through m are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Reference.Boundary
open Response (Normalized)
open Locality (conjugate reweight)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

variable {N : ℕ} {u ε A K : ℝ} {W : ℕ → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {y : ∀ i, V i} {z : ∀ i, W i} {T : ∀ i, W i →L[ℝ] W (i+1)}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : F →L[ℝ] W 0}

structure Sector (L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ) (J : E 0 →L[ℝ] V 0)
    (U : F →L[ℝ] W 0) (T : ∀ i, W i →L[ℝ] W (i+1)) (u : ℝ) where
  includeInput : E 0 →L[ℝ] F
  includeState : ∀ i, V i →L[ℝ] W i.val
  budget : ‖includeInput‖ ≤ 1
  norm : ∀ i, ‖includeState i‖ ≤ 1
  input : ∀ b, U (includeInput b) = includeState 0 (J b)
  layer : ∀ (j : Fin m) x, includeState j.succ (L j x) =
    u • T j.val (includeState j.castSucc x)

namespace Sector

variable (S : Sector L J U T u) (N : ℕ) (x : ∀ i, V i)

def extend (i : ℕ) : W i :=
  if h : i ≤ m then u^(N-i) • S.includeState ⟨i,Nat.lt_succ_of_le h⟩ (x ⟨i,Nat.lt_succ_of_le h⟩) else 0

theorem at_level (i : Fin (m+1)) :
    S.extend N x i.val = u^(N-i.val) • S.includeState i (x i) := by
  rw [extend,dite_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem initial {b : E 0} {w : ∀ i, V i} (hs : Normalized D J L y b w) :
    U (S.includeInput (u^N • b)) = S.extend N (y+w) 0 := by
  change _ = S.extend N (y+w) (0 : Fin (m+1)).val
  rw [S.at_level,Pi.add_apply,hs.initial,map_smul,map_smul,S.input]
  rfl

theorem step {b : E 0} {w : ∀ i, V i} (hs : Normalized D J L y b w) (hn : m ≤ N)
    (j : ℕ) (hj : j < m) :
    S.extend N (y+w) (j+1) = T j (S.extend N (y+w) j) := by
  let i : Fin m := ⟨j,hj⟩
  change S.extend N (y+w) i.succ.val = T i.castSucc.val (S.extend N (y+w) i.castSucc.val)
  rw [S.at_level,S.at_level,Pi.add_apply,Pi.add_apply,hs.layer,S.layer,map_smul,smul_smul,
    ← pow_succ,show N-i.succ.val+1 = N-i.castSucc.val by change N-(j+1)+1 = N-j; omega]
  rfl

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
