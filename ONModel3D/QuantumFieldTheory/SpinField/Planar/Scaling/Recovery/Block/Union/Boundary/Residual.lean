module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Bound
import Mathlib.Tactic.Linarith

/-! A uniformly dominated error that vanishes away from a null boundary
also vanishes in the second moment of the limiting magnetic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {U : Set (Point 2)} {f : SpinTest 2}

theorem supported (hf : HasCompactSupport ⇑f) : ∃ k : ℕ, Supported k f := by
  obtain ⟨B,hB⟩ := hf.isCompact.exists_bound_of_continuousOn
    (continuous_id (X := Point 2)).continuousOn
  obtain ⟨k,hk⟩ := exists_nat_ge B
  exact ⟨k,fun x hx => (hB x hx).trans (hk.trans (le_add_of_nonneg_right zero_le_one))⟩

theorem Supported.dominate {k : ℕ} (hf : Supported k f) {g : SpinTest 2} {C : ℝ}
    (hg : ∀ x, ‖g x‖ ≤ C * ‖f x‖) : Supported k g := by
  have ht : Function.support ⇑g ⊆ Function.support ⇑f := by
    intro x hx h
    have he := hg x
    rw [h,norm_zero,mul_zero] at he
    exact hx (norm_le_zero_iff.mp he)
  exact fun x hx => hf x (closure_mono ht hx)

theorem error_integral (hf : HasCompactSupport ⇑f) {g : ℕ → SpinTest 2}
    (hg : ∀ n x, ‖g n x‖ ≤ 3 * ‖f x‖)
    (he : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop, g n x = 0) :
    Tendsto (fun n => ∫ x, ‖g n x‖^2) atTop (𝓝 0) := by
  let b := fun x => (3 * ‖f x‖)^2
  have hb : Continuous b := (continuous_const.mul f.continuous.norm).pow 2
  have hc : HasCompactSupport b :=
    hf.norm.comp_left (g := fun t : ℝ => (3*t)^2) (by simp)
  have h (n : ℕ) : AEStronglyMeasurable (fun x => ‖g n x‖^2) volume :=
    ((g n).continuous.norm.pow 2).aestronglyMeasurable
  have hm (n : ℕ) : ∀ᵐ x ∂volume, ‖‖g n x‖^2‖ ≤ b x := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg n x) _
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => ‖g n x‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [he] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ h₀ => by simp [h₀])
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => 0) b h (hb.integrable_of_hasCompactSupport hc) hm ht

theorem residual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hf : HasCompactSupport ⇑f) {g : ℕ → SpinTest 2}
    (hg : ∀ n x, ‖g n x‖ ≤ 3 * ‖f x‖)
    (he : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop, g n x = 0) :
    (∀ n, Integrable (fun ω : Field 2 => (ω (g n))^2) μ.toMeasure) ∧
      Tendsto (fun n => ∫ ω : Field 2, (ω (g n))^2 ∂μ.toMeasure) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := supported hf
  obtain ⟨C,_,hc⟩ := bound hν hS ha h hμ k
  have hd (n) := hc (g n) (hk.dominate (hg n))
  have ht := (error_integral hf hg he).const_mul C
  rw [mul_zero] at ht
  exact ⟨fun n => (hd n).1,
    squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => (hd n).2) ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary
end
