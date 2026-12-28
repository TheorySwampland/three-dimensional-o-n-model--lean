module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Plan

/-! Transfer the wall cancellation of all displacements at once.
The absolute mass of the same plan pays its ordinary second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} [IsProbabilityMeasure π]
    {ν : Grid.Law} {r : ℕ} {X : Ξ → Site → Observable}
    {γ c C a D q M U H : ℝ}

theorem PlanBound.prediction_total (h : PlanBound π ν r X H)
    (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt ν r γ c C) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hU : 0 < U)
    (hQ : MemLp (mass r X) 2 (π.prod (freeCube r).toMeasure))
    (hq : lpNorm (mass r X) 2 (π.prod (freeCube r).toMeasure) ≤ U * (D * M ^ q))
    (hsmall : (∫ ξ, wallReading ν (total r (X ξ)) r ∂π) ≤
      U * (D * M ^ q * Real.exp (-(a * M)))) :
    prediction (mean π (fun ξ => total r (X ξ))) r ≤
      2 * U * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  let F := fun p : Ξ × SpinConfiguration 2 => total r (X p.1) p.2
  have hm : Measurable F := by
    simp only [F, total, Finset.sum_apply]
    exact Finset.measurable_fun_sum _ h.measurable
  have hi : Integrable F (π.prod ν.toMeasure) := by
    simp only [F, total, Finset.sum_apply]
    exact integrable_finsetSum _ fun u hu => (h.state u hu).integrable (by norm_num)
  have hs (ξ : Ξ) : DependsOn (total r (X ξ)) (box r : Set Site) := by
    intro σ τ he
    simp only [total, Finset.sum_apply]
    exact Finset.sum_congr rfl fun u hu => h.support u hu ξ he
  have hle (p) : ‖F p‖ ≤ mass r X p := by
    simpa only [F, total, Finset.sum_apply, mass, Real.norm_eq_abs] using
      norm_sum_le (box r) (fun u => X p.1 u p.2)
  have hL : MemLp F 2 (π.prod (freeCube r).toMeasure) :=
    hQ.mono' hm.aestronglyMeasurable (.of_forall hle)
  refine prediction_mean_of_wall hw hp hν hr hU hm hi hL hs hsmall ?_
  have hlt : lpNorm F 2 (π.prod (freeCube r).toMeasure) ≤ U * (D * M ^ q) :=
    (lpNorm_mono_real hQ hle).trans hq
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable] at hlt
  norm_num [Real.norm_eq_abs] at hlt
  rw [Real.sqrt_eq_rpow, ← integral_prod _ hL.integrable_sq]
  exact hlt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
