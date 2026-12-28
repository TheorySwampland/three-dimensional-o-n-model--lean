module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Transport
import Mathlib.Tactic.Positivity

/-! Construction of the selection chart from the fixed column response
and short reference paths. The correction, inverse chart and residual
are shared by every sequence of visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory UniqueCFT.Rigidity
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {β s₀ ℓ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {f : F → F} {x : ℕ → E}
    {J : F ≃L[ℝ] E} {ψ : E → F}

variable {A V M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup M] {m : F → M} {K : ℝ}
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {z : ℕ → A} {v : ℕ → V} {R : V →ₗ[ℝ] A}

/-- Velocity detection is imposed only above the background. The path
comparison uses the residual at the initial point, including on steps
where this residual vanishes. -/
theorem HasChart.of_path
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (h : Relative G f) (hf : AnalyticAt ℝ f 0)
    (hψ : HasStrictFDerivAt ψ (J.symm : E →L[ℝ] F) 0) (hz : ψ 0 = 0)
    (hK : 0 < K) (hm : ∀ᶠ y in 𝓝 (0 : F), ‖m y‖ ≤ K * ‖f y‖)
    (hstep : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      Path.Column (map σ atTop) x (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) z v R ∧
      Path.Transport T (map σ atTop) x (Speed.cost H β s₀ ℓ)
        (fun i => ‖m (ψ (x i))‖) (fun y => J (f (ψ y)))) :
    HasChart ν S p Q := by
  refine HasChart.of_comparison (x := x) hs hℓ hβ hH hv h hf hψ hz ?_
  intro σ hσ hlim
  obtain ⟨hcol, hpath⟩ := hstep σ hσ hlim
  have hw := (hH.tendsto_cost s₀ hℓ hβ).mono_left hσ
  have hc : ContinuousAt (fun y => J (f (ψ y))) 0 :=
    J.continuous.continuousAt.comp (hf.continuousAt.comp_of_eq hψ.continuousAt hz)
  let B := ‖(J.symm : E →L[ℝ] F)‖ + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨hcol.motion hw (Eventually.of_forall (hH.cost_nonneg β s₀)),
    hpath.comparison hcol.near hc (by rw [hz, h.vanishes, map_zero]) (mul_pos hK hB) ?_⟩
  have ht := hψ.continuousAt.tendsto.comp hcol.near
  rw [hz] at ht
  filter_upwards [ht.eventually hm] with i hi
  refine ⟨norm_nonneg _, hi.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  calc
    ‖f (ψ (x i))‖ = ‖J.symm (J (f (ψ (x i))))‖ := by rw [J.symm_apply_apply]
    _ ≤ B * ‖J (f (ψ (x i)))‖ := (J.symm : E →L[ℝ] F).le_of_opNorm_le (lt_add_one _).le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
