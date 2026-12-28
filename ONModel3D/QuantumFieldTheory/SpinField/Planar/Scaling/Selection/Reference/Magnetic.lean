module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Bound
import NonzeroQFT.MomentBound
import NonzeroQFT.MomentTruncation

/-! Realize a prescribed stationary source by a sequence of positive
microscopic experiments. These experiments need not be XY mesh laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Each window has its own source radius. The approximating law at a
given depth is independent of the window. -/
def Approaches (u : ℕ → FieldLaw 2) (G : Source) : Prop :=
  ∀ f : SpinTest 2, ∀ᶠ t : ℝ in 𝓝 0,
    Tendsto (fun n => mgf (fun ω : Field 2 => ω f) (u n).toMeasure t) atTop (𝓝 (G f t))

variable {u : ℕ → FieldLaw 2} {G : Source} {μ : FieldLaw 2}
    {p : Seminorm ℝ (SpinTest 2)} {B : ℝ}

theorem Approaches.comp (h : Approaches u G) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Approaches (u ∘ k) G :=
  fun f => (h f).mono fun _ ht => ht.comp hk

/-- Weak convergence along a subsequence identifies the real source on
a smaller interval, using the bound at twice the parameter. -/
theorem Approaches.generates (h : Approaches u G) (hb : ∀ n, Bounded p B (u n))
    (hw : Tendsto u atTop (𝓝 μ)) : Generates G μ := by
  intro f
  have hs : ∀ᶠ t : ℝ in 𝓝 0, p ((2*t) • f) ≤ 1 := by
    have hc : Tendsto (fun t : ℝ => ‖2*t‖ * p f) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => ‖2*t‖ * p f) by fun_prop).tendsto 0
    simpa only [map_smul_eq_mul] using hc.eventually_le_const zero_lt_one
  filter_upwards [h f, hs] with t ht hs'
  let g (ω : Field 2) := Real.exp (t * ω f)
  have hc : Continuous g := (continuous_const.mul (continuous_eval_const f)).rexp
  have he (ω : Field 2) : Real.exp (ω ((2*t) • f)) = g ω ^ 2 := by
    rw [map_smul, smul_eq_mul, mul_assoc, two_mul, Real.exp_add, sq]
  have hsq (n : ℕ) : Integrable (fun ω => g ω ^ 2) (u n).toMeasure ∧
      (∫ ω, g ω ^ 2 ∂(u n).toMeasure) ≤ B := by
    simpa only [he] using hb n _ hs'
  have hl := NonzeroQFT.integrable_sq_and_integral_le_of_tendsto hw hc
    (fun n => (hsq n).1) (fun n => (hsq n).2)
  exact ⟨((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hl.1).integrable
    (by norm_num), tendsto_nhds_unique
      (NonzeroQFT.tendsto_integral_of_sq_bounds hw hc hl hsq) ht⟩

/-- Joint convergence of the auxiliary experiments, including all mixed
moments. The compactness argument is in the strong Schwartz dual. -/
theorem Approaches.realize (h : Approaches u G) (hp : Continuous p)
    (hb : ∀ n, Bounded p B (u n)) :
    ∃ μ : FieldLaw 2, Generates G μ ∧ HasFieldLimit atTop u μ := by
  have he := uniform_even hb
  obtain ⟨k, μ, hk, hμ⟩ := OrderedPhase.exists_fieldLimit_subseq u p hp he
  have hg := (h.comp hk.tendsto_atTop).generates (fun j => hb (k j)) hμ.1
  refine ⟨μ, hg, OrderedPhase.hasFieldLimit_of_tendsto (tendsto_of_subseq_tendsto ?_) he⟩
  intro v hv
  obtain ⟨l, ν, hl, hν⟩ := OrderedPhase.exists_fieldLimit_subseq (u ∘ v) p hp (he.comp v)
  have hg' := (h.comp (hv.comp hl.tendsto_atTop)).generates (fun j => hb (v (l j))) hν.1
  exact ⟨l, hg'.unique hg ▸ hν.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
