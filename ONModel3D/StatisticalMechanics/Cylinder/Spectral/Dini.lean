module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Resolution
public import Mathlib.Topology.UniformSpace.Dini

/-! Dini convergence for the increasing net of finite diagonal sums
justifies integration over the compact layer, without indexing the spectrum by a sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

theorem continuous_mean (N L : ℕ+) :
    Continuous (fun q : C(Layer N L,ℝ) => ∫ s, q s ∂law N L) := by
  have hc := MeasureTheory.continuous_integral.comp
    (ContinuousMap.toLp (E := ℝ) 1 (law N L) ℝ).continuous
  exact hc.congr fun q => integral_congr_ae (q.coeFn_toLp (p := 1) (𝕜 := ℝ) _)

theorem sum_integral {ι : Type} {g : ι → C(Layer N L, ℝ)} {f : C(Layer N L, ℝ)}
    (hp : ∀ i s, 0 ≤ g i s) (h : ∀ s, HasSum (fun i => g i s) (f s)) :
    HasSum (fun i => ∫ s, g i s ∂law N L) (∫ s, f s ∂law N L) := by
  classical
  have hu : HasSum g f := by
    apply ContinuousMap.tendsto_of_monotone_of_pointwise
    · intro a b hab s
      change (∑ i ∈ a, g i) s ≤ (∑ i ∈ b, g i) s
      rw [ContinuousMap.sum_apply,ContinuousMap.sum_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg hab fun i _ _ => hp i s
    · intro s
      simp only [ContinuousMap.sum_apply]
      exact h s
  refine ((continuous_mean N L).continuousAt.tendsto.comp hu).congr' ?_
  filter_upwards with S
  simp only [Function.comp_apply,ContinuousMap.sum_apply]
  exact integral_finsetSum S (fun i _ => Large.Charge.integrable_of_continuous _ (g i).continuous)

theorem sum_square (β : ℝ) {x : Layer N L → Space N L} (hx : Continuous x) :
    HasSum (fun z => ((∫ s, ‖part β z (x s)‖^2 ∂law N L : ℝ) : ℂ))
      ((∫ s, ‖x s‖^2 ∂law N L : ℝ) : ℂ) := by
  let g (z : ℂ) : C(Layer N L,ℝ) :=
    ⟨fun s => ‖part β z (x s)‖^2, ((part β z).continuous.comp hx).norm.pow 2⟩
  let f : C(Layer N L,ℝ) := ⟨fun s => ‖x s‖^2, hx.norm.pow 2⟩
  exact Complex.ofRealCLM.hasSum (sum_integral (g := g) (f := f) (fun _ _ => sq_nonneg _)
    (fun s => parseval_norm β (x s)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
