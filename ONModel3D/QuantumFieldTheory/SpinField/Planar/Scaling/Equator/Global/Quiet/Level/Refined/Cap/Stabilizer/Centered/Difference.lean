module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Estimate
import Mathlib.Tactic.FinCases

/-! Applying the estimate to the vacuum and to signed pairs removes the vacuum value and enforces internal symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Set Filter Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {B : VonNeumannAlgebra H} {K : Submodule ℂ H}
    {Ω x z y : H} {F : H → ℝ} {C : ℝ}

variable {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

theorem vacuum_pair (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) :
    Quarter.Pairs u v Ω Ω 1 := fun Y hY => by
  rw [Complex.ofReal_one,one_mul]
  exact Quarter.vacuum_pair u v hY

theorem vacuum_value (h : Signal.Estimate u v U K F C) (hΩ : ‖Ω‖ = 1)
    (hu : U Ω = Ω) (hK : Ω ∈ K) : F Ω = 0 := by
  have hs : Scalar.center Ω U Ω = 0 := by
    rw [Scalar.center_apply,hu,inner_self_eq_norm_sq_to_K,hΩ,
      ← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
    simp
  have he := h (x := fun _ : Unit => Ω) (z := fun _ : Unit => Ω)
    (fun _ => 1) (fun _ => vacuum_pair u v) (fun _ => hΩ) (fun _ => hK)
  simpa [Signal.total,hs] using he

theorem same_value (h : Signal.Estimate u v U K F C) (hu : U Ω = Ω)
    (hb : conjugate U B = B) (hp : Quarter.Pairs u v x z 1) (hx : ‖x‖ = 1)
    (hz : z ∈ K) (hm : U z ∈ K) (ht : U (U z) = z) : F (U x) = F x := by
  have hp' := Match.moved hp hu hb
  have hx' := (U.norm_map x).trans hx
  have hs : Scalar.center Ω U (U z) = Scalar.center Ω U z := by
    rw [Scalar.center_apply,Scalar.center_apply,ht,Nest.weight hp hx,Nest.weight hp' hx',add_comm z]
  let a : Fin 2 → ℝ := ![1,-1]
  let X : Fin 2 → H := ![U x,x]
  let Z : Fin 2 → H := ![U z,z]
  have he := h (x := X) (z := Z) a
    (by intro i; fin_cases i; exact hp'; exact hp)
    (by intro i; fin_cases i; exact hx'; exact hx)
    (by intro i; fin_cases i; exact hm; exact hz)
  have hi : |F (U x) - F x| ≤ 0 := by
    simpa [a,X,Z,Signal.total,Fin.sum_univ_two,hs,sub_eq_add_neg] using he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
