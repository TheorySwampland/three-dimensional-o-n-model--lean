module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Result
import Mathlib.Tactic.Positivity

/-! Extract one kernel from pointwise single-cell estimates. Only
the inverse and the high-band bounds are enlarged when a common
stability constant is chosen for different sectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

def Realizes (b : ℕ) (γ c C : ℝ) (q : W →L[ℝ] E) (s : E →L[ℝ] W)
    (T : Point 2 → W →L[ℝ] W) : Prop :=
  ∃ f : Kernel W E b γ c C, f.q = q ∧ f.s = s ∧ f.T = T

variable {q : W →L[ℝ] E} {s : E →L[ℝ] W} {T : Point 2 → W →L[ℝ] W}

theorem realize {L : E ≃L[ℝ] E} {k' h : ℝ} (ho : 1 ≤ C)
    (hk : k ≤ C) (ht : k' ≤ C) (hh : h = (b:ℝ)^(-γ))
    (hi : ∀ v, ‖L.symm v‖ ≤ k'*b^3*‖v‖)
    (hw : ∀ z, ∃ w : First.Layer (T z) q s L k h, ‖z‖ ≤ c → ‖1-q.comp w.A‖ ≤ 1/2) :
    Realizes b γ c C q s T := by
  subst h
  choose w hc using hw
  let f (z : Point 2) : First.Layer (T z) q s L C ((b:ℝ)^(-γ)) := {
    A := (w z).A
    read := (w z).read
    low := (w z).low
    cost := (w z).cost.trans hk
    high := fun v hv => ((w z).high v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (by positivity)) (norm_nonneg _)) }
  refine ⟨⟨q,s,T,L,f,ho,?_,hc⟩,rfl,rfl,rfl⟩
  exact fun v => (hi v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity)) (norm_nonneg _))

theorem Realizes.relax (h : Realizes b γ c C q s T) {δ D : ℝ} (hd : δ ≤ c)
    (hC : C ≤ D) : Realizes b γ δ D q s T := by
  obtain ⟨f,rfl,rfl,rfl⟩ := h
  exact realize (f.one.trans hC) hC hC rfl f.back fun z => ⟨f.w z,fun hz => f.close z (hz.trans hd)⟩

theorem Realizes.project (h : Realizes b γ c C q s T) (x : E) : q (s x) = x := by
  obtain ⟨f,rfl,rfl,rfl⟩ := h
  exact (f.w 0).read x

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
