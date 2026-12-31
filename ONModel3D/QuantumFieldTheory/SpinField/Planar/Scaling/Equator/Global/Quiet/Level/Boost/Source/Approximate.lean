module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Schedule
import Mathlib.Tactic.Linarith

/-! Approximate perturbations of the identity by self-adjoint
analytic elements with the same bound on the increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀

structure Smooth (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (A : H →L[ℂ] H) (a : ℝ) (Y : ℕ → ℂ → H →L[ℂ] H) : Prop where
  orbit : ∀ k, Orbit h h' (Y k)
  bound : ∀ k, ‖Y k 0‖ ≤ a
  self : ∀ k, IsSelfAdjoint (Y k 0)
  strong : ∀ x, Tendsto (fun k => Y k 0 x) atTop (𝓝 (A x))

variable (h h') {A : H →L[ℂ] H}

theorem smooth (ha : A ∈ M) (hs : IsSelfAdjoint A) :
    ∃ Y, Smooth h h' A ‖A‖ Y := by
  obtain ⟨Y,hY,hc⟩ := orbit_approx h h' ha hs
  exact ⟨Y,fun k => (hY k).1,fun k => (hY k).2.1,fun k => (hY k).2.2,hc⟩

theorem smooth_change (ha : A ∈ M) (hs : IsSelfAdjoint A) (hb : ‖A - 1‖ ≤ b - 1) :
    ∃ Y, Smooth h h' A b Y ∧ ∀ k, ‖Y k 0 - 1‖ ≤ b-1 := by
  obtain ⟨Z,hZ⟩ := smooth h h' (sub_mem ha (one_mem _)) (hs.sub (IsSelfAdjoint.one _))
  refine ⟨fun k z => Z k z + 1,⟨fun k => ?_,fun k => ?_,fun k => (hZ.self k).add
    (IsSelfAdjoint.one _),fun x => ?_⟩,fun k => ?_⟩
  · simpa only [one_smul] using (hZ.orbit k).add (Orbit.const 1)
  · refine (norm_add_le _ _).trans ?_
    have he : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    linarith only [he,hZ.bound k,hb]
  · simpa only [_root_.add_apply,_root_.sub_apply,sub_add_cancel] using
      (hZ.strong x).add_const ((1 : H →L[ℂ] H) x)
  · rw [add_sub_cancel_right]
    exact (hZ.bound k).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
