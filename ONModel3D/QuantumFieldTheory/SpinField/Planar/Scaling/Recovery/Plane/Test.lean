module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Gram
import Mathlib.Tactic.Linarith

/-! Testing both halves identifies the two limiting predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open Separation.Transfer (Square)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {Z : ℕ → Ξ → ℝ} {z w : Ξ → ℝ} {c : ℝ}

/-- Approximation of a proposed limit by data against which the actual
predictions have the correct pairing. Each side can use its own tests. -/
def Tested (ρ : Measure Ξ) (Z : ℕ → Ξ → ℝ) (z : Ξ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (H : ℕ → Ξ → ℝ) (h : Ξ → ℝ), Square ρ H h ∧
    (∫ x, (z x - h x)^2 ∂ρ) < ε ∧
    Tendsto (fun n => ∫ x, Z n x * H n x ∂ρ) atTop (𝓝 (∫ x, z x * h x ∂ρ))

theorem Tested.lower (h : Tested ρ Z z) (hz : MemLp z 2 ρ) (hZ : ∀ n, MemLp (Z n) 2 ρ)
    (hs : Tendsto (fun n => ∫ x, Z n x ^ 2 ∂ρ) atTop (𝓝 c)) :
    (∫ x, z x ^ 2 ∂ρ) ≤ c := by
  by_contra! he
  obtain ⟨H,g,hH,hg,hp⟩ := h _ (sub_pos.mpr he)
  have ht := (hs.sub (hp.const_mul 2)).add (pairing hH hH)
  simp only [← sq] at ht
  have hn : 0 ≤ c - 2 * (∫ x, z x * g x ∂ρ) + ∫ x, g x ^ 2 ∂ρ := by
    refine ge_of_tendsto ht (.of_forall fun n => ?_)
    rw [← difference (hZ n) (hH.varying n)]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [difference hz hH.fixed] at hg
  linarith only [hg,hn]

/-- The reflected mixed moment equals the common plane norm before
passing to the limit. Two one-sided tests identify both limits and
force convergence in mean square without assuming that reflection
already fixes the limiting record. -/
theorem paired (hz : MemLp z 2 ρ) (hw : MemLp w 2 ρ) (hZ : ∀ n, MemLp (Z n) 2 ρ)
    (ha : Tested ρ Z z) (hb : Tested ρ Z w)
    (hs : Tendsto (fun n => ∫ x, Z n x ^ 2 ∂ρ) atTop (𝓝 (∫ x, z x * w x ∂ρ))) :
    Square ρ Z z ∧ Square ρ Z w := by
  have h₁ := ha.lower hz hZ hs
  have h₂ := hb.lower hw hZ hs
  have he : 0 ≤ ∫ x, (z x - w x)^2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  rw [difference hz hw] at he
  constructor
  · refine gram hz hZ ?_ ha
    rwa [h₁.antisymm (by linarith only [h₂,he])]
  · refine gram hw hZ ?_ hb
    rwa [h₂.antisymm (by linarith only [h₁,he])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
