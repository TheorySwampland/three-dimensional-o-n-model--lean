module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free

/-! The exact annular change of density first on a finite free graph
and then under exhaustion. The ring and its inverse temperature stay
fixed when the external volume increases. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open Endpoint (spin angles)
open scoped Topology

variable {K R : ℕ} {Λ : Finset Site} {b : ℝ}

private theorem angle_shift (hΛ : band K R ⊆ Λ) (hb : 0 ≤ b) (z : ↥Λ → Circle) :
    let G := graph Λ K R hb
    let F := Bridge.freeGraph betaChi_pos.le Λ
    XY.angleWeight G.charge G.coupling 1 z = Real.exp (shift K R b (spin Λ z)) *
      XY.angleWeight F.charge F.coupling 1 z := by
  have he : (fun x : ↥Λ => (XY.point ∘ spin Λ z) x.val) = z := by
    funext x
    simp only [Function.comp_apply, spin, fillRegion, dite_eq_left x.property]
    exact XY.point.apply_symm_apply (z x)
  have hg := angle_energy (Λ := Λ) K R hb (XY.point ∘ spin Λ z)
  have hf := angle_energy (Λ := Λ) K R betaChi_pos.le (XY.point ∘ spin Λ z)
  have hJ : (graph Λ K R betaChi_pos.le).coupling =
      (Bridge.freeGraph betaChi_pos.le Λ).coupling := by
    funext e
    simp [graph, coupling, Bridge.freeGraph]
  rw [he, hJ] at hf
  rw [he, energy_eq hΛ, Real.exp_add, ← hf] at hg
  exact hg

private theorem free_average (Λ : Finset Site) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    let g := Bridge.freeGraph betaChi_pos.le Λ
    (∫ σ, F σ ∂(XY.freeLaw betaChi Λ).toMeasure) =
      (∫ z, F (spin Λ z) * XY.angleWeight g.charge g.coupling 1 z ∂XY.product ↥Λ) /
        XY.partition g.charge g.coupling 1 := by
  intro g
  rw [Bridge.Prediction.free_integral betaChi_pos.le Λ hF,
    ← (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding]
  simp only [Bridge.Prediction.density_eq, Bridge.vacuum, Bridge.Graph.weaken_one,
    spin, Homeomorph.symm_apply_apply]
  rfl

/-- On every volume containing the band, the finite angular integral
is the normalized tilt of the critical free expectation. -/
theorem finite_average (hΛ : band K R ⊆ Λ) (hb : 0 ≤ b) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    (∫ z, F (spin Λ z) ∂(angles (graph Λ K R hb)).toMeasure) =
      (∫ σ, F σ * Real.exp (shift K R b σ) ∂(XY.freeLaw betaChi Λ).toMeasure) /
        (∫ σ, Real.exp (shift K R b σ) ∂(XY.freeLaw betaChi Λ).toMeasure) := by
  have he := (continuous_shift K R b).rexp
  let g := graph Λ K R hb
  change (∫ z, F (spin Λ z) ∂FixedCenter.Four.Word.law g.charge g.coupling) = _
  rw [FixedCenter.Four.Word.integral_law, XY.angleAverage, XY.partition,
    free_average Λ (hF.fun_mul he), free_average Λ he,
    div_div_div_cancel_right₀ (XY.partition_pos _ _ _).ne']
  simp only [g, angle_shift hΛ hb, mul_assoc]

/-- Exhaust the lattice in the actual ring temperature, using only the
weak convergence of the original critical free volumes. -/
theorem tendsto_average (K R : ℕ) (hb : 0 ≤ b) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    Tendsto (fun Λ : Finset Site =>
        ∫ z, F (spin Λ z) ∂(angles (graph Λ K R hb)).toMeasure)
      atTop (𝓝 (∫ σ, F σ ∂(state K R b).toMeasure)) := by
  have ht : Tendsto (XY.freeLaw betaChi) atTop (𝓝 (XY.freeState betaChi)) :=
    XY.tendsto_freeLaw betaChi_pos.le (Ω := id) (fun S => eventually_ge_atTop S)
  have hlim {H : SpinConfiguration 2 → ℝ} (h : Continuous H) :
      Tendsto (fun Λ => ∫ σ, H σ ∂(XY.freeLaw betaChi Λ).toMeasure) atTop
        (𝓝 (∫ σ, H σ ∂(XY.freeState betaChi).toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨H, h⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp ht
  have he := (continuous_shift K R b).rexp
  have hz : 0 < ∫ σ, Real.exp (shift K R b σ) ∂(XY.freeState betaChi).toMeasure :=
    integral_exp_pos (he.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hstate : (∫ σ, F σ ∂(state K R b).toMeasure) =
      (∫ σ, F σ * Real.exp (shift K R b σ) ∂(XY.freeState betaChi).toMeasure) /
        (∫ σ, Real.exp (shift K R b σ) ∂(XY.freeState betaChi).toMeasure) := by
    rw [state, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    dsimp only
    rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm]
  rw [hstate]
  refine ((hlim (hF.fun_mul he)).div (hlim he) hz.ne').congr' ?_
  filter_upwards [eventually_ge_atTop (band K R)] with Λ hΛ
  exact (finite_average hΛ hb hF).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
