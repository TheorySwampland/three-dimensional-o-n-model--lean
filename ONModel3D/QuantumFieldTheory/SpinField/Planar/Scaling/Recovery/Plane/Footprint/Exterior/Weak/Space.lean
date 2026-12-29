module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak

open Filter
open scoped RealInnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : E →ₗᵢ[ℝ] H) (U : Ultrafilter ℕ) (Q : ℕ → Submodule ℝ H)

/-- All weak magnetic limits of bounded vectors in a moving lattice record.
The same ultrafilter is used for every linear combination. -/
def limits : Submodule ℝ E where
  carrier := {y | ∃ (f : ℕ → H) (C : ℝ), (∀ᶠ i in U, ‖f i‖ ≤ C) ∧
    (∀ᶠ i in U, f i ∈ Q i) ∧
    ∀ x : E, Tendsto (fun i => ⟪J x,f i⟫) U (𝓝 ⟪x,y⟫)}
  zero_mem' := ⟨fun _ => 0,0,.of_forall fun _ => norm_zero.le,
    .of_forall fun i => (Q i).zero_mem,fun _ => by simp⟩
  add_mem' := by
    rintro y z ⟨f,C,hc,hf,hy⟩ ⟨g,D,hd,hg,hz⟩
    refine ⟨fun i => f i + g i,C+D,?_,?_,fun x => ?_⟩
    · filter_upwards [hc,hd] with i hi hj
      exact (norm_add_le _ _).trans (add_le_add hi hj)
    · filter_upwards [hf,hg] with i hi hj
      exact (Q i).add_mem hi hj
    · simpa only [inner_add_right] using (hy x).add (hz x)
  smul_mem' := by
    rintro a y ⟨f,C,hc,hf,hy⟩
    refine ⟨fun i => a • f i,‖a‖*C,?_,hf.mono fun i hi => (Q i).smul_mem _ hi,fun x => ?_⟩
    · filter_upwards [hc] with i hi
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    · simpa only [inner_smul_right] using (hy x).const_mul a

theorem limits_mono {P : ℕ → Submodule ℝ H} (h : ∀ᶠ i in U, Q i ≤ P i) :
    limits J U Q ≤ limits J U P := by
  rintro y ⟨f,C,hb,hf,hy⟩
  exact ⟨f,C,hb,(h.and hf).mono fun _ hi => hi.1 hi.2,hy⟩

variable [CompleteSpace E] [CompleteSpace H]

theorem extract {f : ℕ → H} {C : ℝ} (hb : ∀ᶠ i in U, ‖f i‖ ≤ C)
    (hf : ∀ᶠ i in U, f i ∈ Q i) :
    ∃ y ∈ limits J U Q, ∀ x : E, Tendsto (fun i => ⟪J x,f i⟫) U (𝓝 ⟪x,y⟫) := by
  obtain ⟨z,hz⟩ := Scaling.Selection.Return.exists_weak_limit U f hb
  let y := J.toContinuousLinearMap.adjoint z
  have h (x : E) : Tendsto (fun i => ⟪J x,f i⟫) U (𝓝 ⟪x,y⟫) := by
    rw [show y = J.toContinuousLinearMap.adjoint z from rfl,
      ContinuousLinearMap.adjoint_inner_right]
    exact hz (innerSL ℝ (J x))
  exact ⟨y,⟨f,C,hb,hf,h⟩,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak
end
