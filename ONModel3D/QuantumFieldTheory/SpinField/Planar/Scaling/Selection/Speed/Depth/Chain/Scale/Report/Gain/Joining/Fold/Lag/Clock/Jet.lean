module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Rung
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.CPolynomial

/-! Uniform scalar tests of a vector-valued analytic substitution. The neighborhood works at every order, with no symmetry requirement on the sampled multilinear series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Finset Selection.Path Selection.Path.Series
open scoped Topology ENNReal

variable {X E A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]

structure Tested (f : X → A) (p : FormalMultilinearSeries ℝ X A) (n : ℕ) : Prop where
  regular : AnalyticAt ℝ f 0
  value : ∀ (L : A →L[ℝ] ℝ) (i : ℕ), i ≤ n → ∀ x, jetValue (L ∘ f) i x = L (p i (fun _ => x))

theorem polynomial (q : FormalMultilinearSeries ℝ X E) (n : ℕ) :
    AnalyticAt ℝ (q.partialSum n) 0 := by
  change AnalyticAt ℝ (fun z => ∑ i ∈ range n, q i (fun _ => z)) 0
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (q i).analyticAt.comp (f := fun z : X => fun _ : Fin i => z)
    (AnalyticAt.pi (f := fun _ : Fin i => id) fun _ => analyticAt_id)

theorem tests [CompleteSpace A] {f : E → A} {p : FormalMultilinearSeries ℝ E A} {z : E}
    (h : HasFPowerSeriesAt f p z) :
    ∀ᶠ y in 𝓝 z, ∀ q : FormalMultilinearSeries ℝ X E, origin q = y → ∀ n,
      Tested (f ∘ q.partialSum (n+1)) (substitute p z q) n := by
  obtain ⟨ρ,hρ⟩ := h
  filter_upwards [Metric.eball_mem_nhds _ hρ.r_pos] with y hy q hq n
  subst y
  have he : (‖origin q - z‖₊ : ℝ≥0∞) < ρ := by
    simpa [eDist_eq_eNorm_sub] using! hy
  have hg := hρ.changeOrigin he
  rw [add_sub_cancel] at hg
  refine ⟨hg.hasFPowerSeriesAt.analyticAt.comp_of_eq (polynomial q _) (partialSum_zero q n),?_⟩
  intro L i hi x
  have hL := (L.comp_hasFPowerSeriesOnBall hg).hasFPowerSeriesAt
  rw [← Function.comp_assoc,polynomial_at q hL hi,linear_compose]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
