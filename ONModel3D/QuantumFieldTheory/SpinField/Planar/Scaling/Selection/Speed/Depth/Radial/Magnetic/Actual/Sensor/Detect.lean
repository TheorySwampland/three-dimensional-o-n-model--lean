module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Limit
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-! A detector that separates stationary responses controls every
normalized limit of a moving coefficient sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Asymptotics Real
open Chain.Scale.Report.Gain.Carrier.Recursion (Detects)
open scoped Topology

variable {E X σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter σ} {K : σ → ℕ} {γ c C B : ℝ}
    {J : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}
    {M : ℕ → E →L[ℝ] E} {b : σ → ℤ → E} {x ρ A : σ → ℝ}

def Separates (M : ℕ → E →L[ℝ] E) (H : ℕ → ℕ → E →L[ℝ] X) : Prop :=
  ∀ v : E, v ≠ 0 → v = ∑' k, M k v → law H v ≠ 0

variable [CompleteSpace X]

theorem Kernel.normalized (h : Kernel l K J H c C) (hγ : 0 ≤ γ) (hc : γ < c)
    (hA : ∀ᶠ s in l, 0 < A s ∧
      ∀ i : ℤ, i.natAbs ≤ K s → ‖b s i‖ ≤ A s * exp (γ*i.natAbs))
    {v : E} (ht : ∀ i : ℤ, Tendsto (fun s => (A s)⁻¹ • b s i) l (𝓝 v)) :
    Tendsto (fun s => (A s)⁻¹ • response (K s) (J s) (b s)) l (𝓝 (law H v)) := by
  have he : ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ K s →
      ‖(A s)⁻¹ • b s i‖ ≤ 1 * exp (γ*i.natAbs) := by
    filter_upwards [hA] with s hs i hi
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs.1).le,one_mul,inv_mul_le_iff₀ hs.1]
    exact hs.2 _ hi
  exact (h.read (b := fun s i => (A s)⁻¹ • b s i) hγ hc zero_le_one he ht).congr
    fun s => scale _ _ _ _

theorem Kernel.detects (h : Kernel l K J H c C) (hγ : 0 ≤ γ) (hc : γ < c)
    (hs : Separates M H)
    (hJ : (fun s => response (K s) (J s) (b s)) =O[l] fun s => x s + ρ s) :
    Detects l K M γ b ρ x := by
  intro U hU A v hv hfix hA hρ ht hx
  apply hs v hv hfix
  refine tendsto_nhds_unique ((h.mono hU).normalized hγ hc hA ht) ?_
  obtain ⟨D,_,hd⟩ := (hJ.mono hU).exists_pos
  have he := (hx.add hρ).norm.const_mul D
  rw [add_zero,norm_zero,mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hd.bound] with s h₁
  rw [norm_smul,← add_div,div_eq_inv_mul,norm_mul,mul_left_comm D]
  exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
