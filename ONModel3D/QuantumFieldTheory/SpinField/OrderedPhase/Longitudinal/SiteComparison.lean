module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WeightedVariance

/-! The posterior variance comparison for a finite family of distinct sites,
longitudinal-zero/proof.md, lines 84–93. The record product and both signed
sums use the same bijection onto the observation window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Charge (Residual axisSum)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {u v z : Residual i j} {c d p : ℝ} {F : ℝ → ℝ}

theorem variance_sites_weighted {I : Type} [Fintype I] (hij : i ≠ j) (hN : 3 ≤ N.val)
    (hβ : 0 < β) (hν : Face.IsMaximal β u.val ν) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d) (x : I → Site) (hx : Function.Injective x)
    (hF : IsRecordResponse F) (ω : I → Sparse.Record) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (b : I → ℝ) :
    let P := fun s : Spin N => F (c * s.val u.val + d * s.val v.val)
    let V := fun s : Spin N => d * s.val u.val - c * s.val v.val
    let Z := fun s : Spin N => s.val z.val
    let W := fun σ : SpinConfiguration N => Sparse.recordWeight p (fun k => P (σ (x k))) ω
    ∃ a : ℝ, (∫ σ, W σ * ((∑ k, b k * V (σ (x k))) - a)^2 ∂ν.toMeasure) ≤
      ∫ σ, W σ * (∑ k, b k * Z (σ (x k)))^2 ∂ν.toMeasure := by
  let Λ := Finset.univ.image x
  let e : I ≃ ↥Λ := (Equiv.ofInjective x hx).trans
    (Set.equivOfEq (show Set.range x = (Λ : Set Site) by simp [Λ]))
  have huv' : u.val ≠ v.val := fun h => huv (Subtype.ext h)
  have hzu : z.val ≠ u.val := fun h => huz (Subtype.ext h.symm)
  have hzv : z.val ≠ v.val := fun h => hvz (Subtype.ext h.symm)
  let π (σ : SpinConfiguration N) (a : ↥Λ) := rotateSpin (oblique huv' hcd) (σ a.val)
  have hπ (σ : SpinConfiguration N) (k : I) :
      (π σ (e k)).val = oblique huv' hcd (σ (x k)).val := rfl
  have hw (σ : SpinConfiguration N) :
      localRecordWeight u.val F (ω ∘ e.symm) p (π σ) =
        Sparse.recordWeight p (fun k => F (c * (σ (x k)).val u.val + d * (σ (x k)).val v.val)) ω := by
    rw [localRecordWeight, Sparse.recordWeight, ← e.prod_comp]
    simp only [Function.comp_apply, e.symm_apply_apply, hπ, oblique_first, Sparse.recordWeight]
  have hs (q : Fin N) (σ : SpinConfiguration N) :
      axisSum q (b ∘ e.symm) (π σ) = ∑ k, b k * oblique huv' hcd (σ (x k)).val q := by
    rw [axisSum, ← e.sum_comp]
    simp only [Function.comp_apply, e.symm_apply_apply, hπ]
  obtain ⟨a,ha⟩ := variance_selected_weighted hij hN hβ hν huv huz hvz hcd hd Λ hF
    (ω ∘ e.symm) hp (b ∘ e.symm)
  change (∫ σ, localRecordWeight u.val F (ω ∘ e.symm) p (π σ) *
      (axisSum v.val (b ∘ e.symm) (π σ) - a)^2 ∂ν.toMeasure) ≤
    ∫ σ, localRecordWeight u.val F (ω ∘ e.symm) p (π σ) *
      (axisSum z.val (b ∘ e.symm) (π σ))^2 ∂ν.toMeasure at ha
  simp only [hw, hs, oblique_second, oblique_other huv' hcd hzu hzv] at ha
  exact ⟨a,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
