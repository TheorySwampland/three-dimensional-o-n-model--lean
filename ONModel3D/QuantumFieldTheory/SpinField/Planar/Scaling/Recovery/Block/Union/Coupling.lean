module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling.Row
public import Mathlib.Tactic.Linarith

/-! # Transferring mean-square predictions on a regional record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Coupling

open MeasureTheory Filter
open Critical QFTInfra.Foundation
open Cell (read Row)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2} {μ : FieldLaw 2} {b : ℕ → Cut}
    {D : Set (Point 2)}

open Strong.Coupling (chain row_memLp map_error)

variable [IsProbabilityMeasure ρ]
    {Z : ℕ → Ξ → ℝ} {P : Field 2 → ℝ} {u : ∀ j, Row j → ℝ}

theorem transfer (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hb : Block.Generates D μ b)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ (fun n ξ => F n ξ f)
      atTop (fun ξ => G ξ f))
    (hZ : ∀ n, Measurable (Z n)) (hZi : ∀ n, Integrable (fun ξ => Z n ξ ^ 2) ρ)
    (hP : Measurable P) (hPi : Integrable (fun ω => P ω ^ 2) μ.toMeasure)
    (hu : Tendsto (fun j => ∫ ω, (u j (read b j ω) - P ω)^2 ∂μ.toMeasure) atTop (𝓝 0))
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (∫ ξ, (Z n ξ - u j (read b j (F n ξ)))^2 ∂ρ) < ε) :
    Tendsto (fun n => ∫ ξ, (Z n ξ - P (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  have hz (n) : MemLp (Z n) 2 ρ :=
    (memLp_two_iff_integrable_sq (hZ n).aestronglyMeasurable).mpr (hZi n)
  have hp : MemLp P 2 (ρ.map G) := by
    rw [hlaw]
    exact (memLp_two_iff_integrable_sq hP.aestronglyMeasurable).mpr hPi
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε/9 := by positivity
  obtain ⟨j,hj,hj'⟩ := ((hu.eventually_lt_const hd).and (hv _ hd)).exists
  have hy := row_of_tests hF hG hlaw hb (fun i => ht (b i).test) j (u j)
  filter_upwards [hj',hy.eventually_lt_const hd] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hx := chain (hz n) (row_memLp ρ b j (u j) (hF n))
    (row_memLp ρ b j (u j) hG) (hp.comp_of_map hG.aemeasurable)
  simp only [Function.comp_apply,map_error hG hlaw hP] at hx
  exact hx.trans_lt (by linarith only [hn,hn',hj])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Coupling
end
