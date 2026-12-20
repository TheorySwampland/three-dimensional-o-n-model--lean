module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Selected

/-! The selected posterior comparison in longitudinal-zero/proof.md, lines 84–93,
written as weighted integrals against the original Gibbs law. The center is
the posterior mean for the fixed record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open Critical.Charge (Residual axisSum continuous_axisSum)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {u v z : Residual i j} {c d p : ℝ} {F : ℝ → ℝ}

theorem variance_selected_weighted (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hν : Face.IsMaximal β u.val ν) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d) (Λ : Finset Site) (hF : IsRecordResponse F)
    (ω : ↥Λ → Sparse.Record) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b : ↥Λ → ℝ) :
    let π := fun (σ : SpinConfiguration N) (x : ↥Λ) => rotateSpin
      (oblique (x := u.val) (y := v.val) (fun e => huv (Subtype.ext e)) hcd) (σ x.val)
    let W := fun σ => localRecordWeight u.val F ω p (π σ)
    ∃ a : ℝ, (∫ σ, W σ * (axisSum v.val b (π σ) - a)^2 ∂ν.toMeasure) ≤
      ∫ σ, W σ * (axisSum z.val b (π σ))^2 ∂ν.toMeasure := by
  let U := oblique (x := u.val) (y := v.val) (fun e => huv (Subtype.ext e)) hcd
  let f (σ : SpinConfiguration N) (x : ↥Λ) := σ x.val
  let g (η : ↥Λ → Spin N) (x : ↥Λ) := rotateSpin U (η x)
  have hf : Continuous f := continuous_pi fun x => continuous_apply x.val
  have hg : Continuous g := continuous_pi fun x => (rotateSpin U).continuous.comp (continuous_apply x)
  let μ := (ν.map f).map g
  let W := localRecordWeight u.val F ω p
  have hW : Continuous W := continuous_localRecordWeight u.val hF ω p
  have hw : ∀ η, 0 < W η := localRecordWeight_pos u.val hF ω hp
  let ρ := reweight μ hW hw
  have hmap {G : (↥Λ → Spin N) → ℝ} (hG : Continuous G) :
      (∫ η, G η ∂ρ.toMeasure) =
        (∫ σ, W (g (f σ)) * G (g (f σ)) ∂ν.toMeasure) / (∫ η, W η ∂μ.toMeasure) := by
    rw [integral_reweight μ hW hw]
    refine congrArg (fun t : ℝ => t / (∫ η, W η ∂μ.toMeasure)) ?_
    have h₁ : Continuous (fun η => G η * W η) := hG.mul hW
    have h₂ : Continuous (fun η => G (g η) * W (g η)) := h₁.comp hg
    unfold μ
    rw [ProbabilityMeasure.toMeasure_map, integral_map hg.aemeasurable h₁.aestronglyMeasurable,
      ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable h₂.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hv : variance (axisSum v.val b) ρ.toMeasure ≤ ∫ η, (axisSum z.val b η)^2 ∂ρ.toMeasure :=
    variance_selected_le hij hN hβ hν huv huz hvz hcd hd Λ hF ω hp b
  let a := ∫ η, axisSum v.val b η ∂ρ.toMeasure
  have hV := continuous_axisSum v.val b
  rw [variance_eq_integral hV.aemeasurable] at hv
  rw [hmap (G := fun η => (axisSum v.val b η - a)^2) ((hV.sub continuous_const).pow 2),
    hmap (G := fun η => (axisSum z.val b η)^2) ((continuous_axisSum z.val b).pow 2)] at hv
  exact ⟨a, (div_le_div_iff_of_pos_right (integral_weight_pos μ hW hw)).mp hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
