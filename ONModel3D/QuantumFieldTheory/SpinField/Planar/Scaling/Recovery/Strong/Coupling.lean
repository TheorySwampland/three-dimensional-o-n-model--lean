module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.Tactic.Linarith

/-! Keep the row length fixed while refining the mesh. Uniform
approximation at the mesh and an approximation of the limiting
projection then give convergence on the original coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling

open Critical Filter MeasureTheory
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2} {μ : FieldLaw 2} {b : ℕ → Cut}

variable [IsProbabilityMeasure ρ]
    {Z : ℕ → Ξ → ℝ} {P : Field 2 → ℝ} {u : ∀ j, Cell.Row j → ℝ}

theorem transfer_of_tests (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hb : Generates μ b)
    (ht : ∀ i, TendstoInMeasure ρ (fun n ξ => F n ξ (b i).test)
      atTop (fun ξ => G ξ (b i).test))
    (hZ : ∀ n, Measurable (Z n)) (hZi : ∀ n, Integrable (fun ξ => Z n ξ ^ 2) ρ)
    (hP : Measurable P) (hPi : Integrable (fun ω => P ω ^ 2) μ.toMeasure)
    (hu : Tendsto (fun j => ∫ ω, (u j (Cell.read b j ω) - P ω)^2 ∂μ.toMeasure) atTop (𝓝 0))
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (∫ ξ, (Z n ξ - u j (Cell.read b j (F n ξ)))^2 ∂ρ) < ε) :
    Tendsto (fun n => ∫ ξ, (Z n ξ - P (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  have hZ' (n) : MemLp (Z n) 2 ρ :=
    (memLp_two_iff_integrable_sq (hZ n).aestronglyMeasurable).mpr (hZi n)
  have hP' : MemLp P 2 (ρ.map G) := by
    rw [hlaw]
    exact (memLp_two_iff_integrable_sq hP.aestronglyMeasurable).mpr hPi
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε/9 := by positivity
  obtain ⟨j,hj,hz⟩ := ((hu.eventually_lt_const hd).and (hv _ hd)).exists
  have hy := (row_of_tests hF hG hlaw hb ht j (u j)).eventually_lt_const hd
  filter_upwards [hz,hy] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hx := chain (hZ' n) (row_memLp ρ b j (u j) (hF n))
    (row_memLp ρ b j (u j) hG) (hP'.comp_of_map hG.aemeasurable)
  simp only [Function.comp_apply,map_error hG hlaw hP] at hx
  exact hx.trans_lt (by linarith only [hn,hn',hj])

theorem transfer (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hb : Generates μ b)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ (fun n ξ => F n ξ f)
      atTop (fun ξ => G ξ f))
    (hZ : ∀ n, Measurable (Z n)) (hZi : ∀ n, Integrable (fun ξ => Z n ξ ^ 2) ρ)
    (hP : Measurable P) (hPi : Integrable (fun ω => P ω ^ 2) μ.toMeasure)
    (hu : Tendsto (fun j => ∫ ω, (u j (Cell.read b j ω) - P ω)^2 ∂μ.toMeasure) atTop (𝓝 0))
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (∫ ξ, (Z n ξ - u j (Cell.read b j (F n ξ)))^2 ∂ρ) < ε) :
    Tendsto (fun n => ∫ ξ, (Z n ξ - P (G ξ))^2 ∂ρ) atTop (𝓝 0) :=
  transfer_of_tests hF hG hlaw hb (fun i => ht (b i).test) hZ hZi hP hPi hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Coupling
