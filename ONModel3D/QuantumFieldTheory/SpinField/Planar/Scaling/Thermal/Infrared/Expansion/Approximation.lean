module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Cone

/-! Photograph a fixed exterior test by a sequence of bounded
linear measurements. The lattice approximation and its radial vector
are compared before any choice of a convergent subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Stress.Insertion.Radial hiding Band
open Correlation (tick tick_unit tick_add)
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ J p : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space G Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {u : ℕ → Space G Δ} {φ : ℕ → ℕ}

def Approximates (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ)
    (m : ℕ → ℝ) (b : Space G Δ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ A, (∀ x, |⟪x,f A⟫_ℝ - b x| ≤ ε * ‖x‖) ∧
    ∀ᶠ i in atTop, |m i - R 0 i A| ≤ ε

variable {m : ℕ → ℝ} {b : Space G Δ → ℝ}

theorem Approximates.limit (h : Approximates f R m b)
    (hφ : StrictMono φ) (hr : Represents f R φ u) :
    Tendsto (m ∘ φ) atTop (𝓝 (b (u 0))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / (‖u 0‖+2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,ha,hA⟩ := h _ hd
  filter_upwards [hφ.tendsto_atTop.eventually hA,
    Metric.tendsto_nhds.mp (hr 0 A) _ hd] with i hi hh
  rw [Real.dist_eq] at hh ⊢
  rw [Function.comp_apply]
  refine (abs_sub_le _ (R 0 (φ i) A) _).trans_lt ?_
  refine (add_le_add hi (abs_sub_le _ ⟪u 0,f A⟫_ℝ _)).trans_lt ?_
  refine (add_lt_add_right (add_lt_add_of_lt_of_le hh (ha (u 0))) δ).trans_eq ?_
  have ht : δ * (‖u 0‖+2) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
