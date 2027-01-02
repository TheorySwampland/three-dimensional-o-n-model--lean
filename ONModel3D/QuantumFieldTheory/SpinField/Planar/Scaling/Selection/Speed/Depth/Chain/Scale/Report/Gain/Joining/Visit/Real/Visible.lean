module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Nil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Arithmetic

/-! Identify all weighted table columns with the same real observations on a common stationary neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace

open BoundedContinuousFunction Filter Module Reference
open Chain.Scale
open UniqueCFT.Rigidity.Arc (complexSeries)
open Letter.Period.Magnetic.Germ (sample)
open Network.Flow.Grade (Realizes)
open scoped Topology Chain.Scale.Nearby

variable {A ι X κ : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℝ} {P : Letter.Pattern A → MvPowerSeries ι ℝ}
    {c : Letter.Pattern A → ℝ} {Z : (ι → ℝ) → Nearby.TableSpace A}
    {g : κ → (ι → ℝ) → ℝ} {H : (ι → ℝ) → Reference.Table A}

theorem TableData.visible (h : TableData F P c Z)
    (hi : Letter.Stationary.Generates (fun i => complexSeries ι (F i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (ha : ∀ᶠ x in 𝓝 0, ∀ t : Letter.Pattern A, AnalyticAt ℝ (fun z => H z t.1 t.2) x)
    (he : ∀ M, ∀ t : Letter.Pattern A,
      sample F M (fun z => H z t.1 t.2) = Word.Profile.reduce F M (P t)) :
    ∀ᶠ z in 𝓝 (0:X), (fun i => g i (b.equivFunL z)) = 0 →
      table b c Z z = H (b.equivFunL z) := by
  let p := fun t => MvPowerSeries.C (c t) * P t
  have hl : ∀ᶠ x in 𝓝 0, ∀ t, AnalyticAt ℝ (fun z => Z z t) x := by
    filter_upwards [h.analytic.eventually_analyticAt] with x hx t
    exact ((evalCLM ℝ t).analyticAt _).comp hx
  have hx (t) : Realizes F (p t) (fun z => Z z t) := ⟨hl.self_of_nhds t,h.agrees t⟩
  have hy (t) : Realizes F (p t) (fun z => c t * H z t.1 t.2) := by
    have hr : Realizes F (P t) (fun z => H z t.1 t.2) :=
      .of_sample (ha.self_of_nhds t) fun M => (he M t).symm
    unfold p
    rw [MvPowerSeries.c_eq_algebraMap]
    exact (Realizes.constant F (c t)).mul hr
  have hh := Network.Flow.Grade.identity hi hg hz hx hy
    ((hl.and ha).mono fun _ h t => ⟨h.1 t,analyticAt_const.fun_mul (h.2 t)⟩)
  filter_upwards [(b.equivFunL.continuous.tendsto' 0 0 (map_zero _)).eventually hh]
    with z h₀ hv
  funext S a
  rw [table,h₀ hv ⟨S,a⟩]
  exact mul_div_cancel_left₀ _ (h.positive _).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
end
