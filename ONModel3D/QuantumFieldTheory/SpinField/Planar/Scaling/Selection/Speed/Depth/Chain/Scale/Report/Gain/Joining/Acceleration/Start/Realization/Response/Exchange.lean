module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exchange

/-! A variable positive price in a physical symbol can be absorbed into the integrating measure. The arc sampler then commutes with the resulting weighted integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Letter.Period
open Letter.Period.Magnetic.Germ (sample specialize formal)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Network Network.Flow
open Filter MeasureTheory Finset
open scoped Classical Topology

variable {n : ℕ} {f g : ℝ → ℝ} {a b : Jet ℂ n}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {κ : Type} {F : Frame κ} {o : F.Tables} {η : Wide}
    {d M : ℕ} {D : Fin d → MvPowerSeries (Fin d) ℝ}
    (hn : n ≤ M) {φ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n}
    {γ : ℝ → Fin d → ℝ}
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) (hφ : Probe.Sampled γ φ)
    {ξ : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ ξ 0) (hb : ξ 0 = F.slice o η.width)
    {v : ℝ → Fin d → ℝ} {z : Fin d → Jet ℂ n}
    (hv : AnalyticAt ℝ v 0) (hz : ∀ i, Probe.jet n (fun τ => v τ i) = z i)
local notation "π₀" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "R₀" => Start.Contact.raw F o η (ξ ∘ γ)
local notation "J₀" => Joint.Density.result D M (π₀) z η ξ
local notation "W₀" => Joint.Density.word D M (π₀) o η ξ
variable {Y P : Type} [MeasurableSpace Y] [MeasurableSpace P]
    {ν : Measure Y} {p : Y → P} (hp : Measurable p) {m : Y → ℝ}
    (E : F.Quantity o P)
    (hm : Integrable (fun y => m y * E.weight.level η (p y)) ν)
local notation "symbol₀" => Joint.Density.scalar o η ξ E
local notation "table₀" => fun x => E.map (Joint.Density.sheet o η ξ x)

include hx hb hp hm

theorem integral_analytic :
    AnalyticAt ℝ (fun x => ∫ y, m y * symbol₀ (p y) x ∂ν) 0 ∧
      ∀ᶠ x in 𝓝 0, Integrable (fun y => m y * symbol₀ (p y) x) ν := by
  have ha := Joint.Density.sheet_analytic o η hx
  have h₁ := Joint.Density.sheet_base o η hb
  have hu := E.analytic.comp_of_eq ha h₁
  have hv := ha.continuousAt.tendsto
  rw [h₁] at hv
  have hf : Measurable (fun y => (η,p y)) := measurable_const.prodMk hp
  let H := Joint.Density.integrate hf hm
  have he : ∀ᶠ x in 𝓝 0, (fun y => m y * E.weight.level η (p y) * (table₀) x (η,p y)) =
      fun y => m y * symbol₀ (p y) x := by
    filter_upwards [hv.eventually E.eval] with x h
    funext y
    rw [mul_assoc,mul_comm (E.weight.level _ _),h]
    rfl
  constructor
  · refine ((H.analyticAt _).comp hu).congr ?_
    filter_upwards [he] with x h
    exact congrArg (fun f : Y → ℝ => ∫ y, f y ∂ν) h
  filter_upwards [he] with x h
  rw [← h]
  exact Joint.Density.integrable hf hm ((table₀) x)

theorem integral_read (D : Fin d → MvPowerSeries (Fin d) ℝ) (M : ℕ)
    (μ : Module.Dual ℝ (Separated.Quotient D M)) :
    Integrable (fun y => m y * μ (Joint.Density.read o η ξ D M E (p y))) ν ∧
      μ (Letter.Period.Magnetic.Germ.sample D M (fun x => ∫ y, m y * symbol₀ (p y) x ∂ν)) =
        ∫ y, m y * μ (Joint.Density.read o η ξ D M E (p y)) ∂ν := by
  have ha := Joint.Density.sheet_analytic o η hx
  have h₁ := Joint.Density.sheet_base o η hb
  have hu := E.analytic.comp_of_eq ha h₁
  have hv := ha.continuousAt.tendsto
  rw [h₁] at hv
  have hf : Measurable (fun y => (η,p y)) := measurable_const.prodMk hp
  have he := Joint.Density.exchange hf hm D M hu 1 μ
  have ht (y : Y) :
      m y * μ (Joint.Density.read o η ξ D M E (p y)) = m y * E.weight.level η (p y) *
        μ (Letter.Period.Magnetic.Germ.sample D M (fun x => (table₀) x (η,p y) * 1)) := by
    rw [Joint.Density.sample_form o η D M hx hb E]
    have hv' := Mark.Trace.const_mul (J := Separated.Quotient D M)
      (Mark.Trace.jet D M) (E.weight.level η (p y))
      (((Table.eval (η,p y)).analyticAt _).comp hu)
    have hh : Letter.Period.Magnetic.Germ.sample D M (fun x => (table₀) x (η,p y) * E.weight.level η (p y)) =
        E.weight.level η (p y) • Letter.Period.Magnetic.Germ.sample D M (fun x => (table₀) x (η,p y)) := by
      simp only [mul_comm _ (E.weight.level _ _)]
      exact hv'.trans (Algebra.smul_def _ _).symm
    rw [hh,map_smul,smul_eq_mul,mul_assoc]
    simp only [mul_one]
  have hh := funext ht
  rw [hh]
  refine ⟨he.1, (congrArg μ (Slot.Grid.congr D M ?_)).trans he.2⟩
  filter_upwards [hv.eventually E.eval] with x h
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [mul_one,mul_assoc,mul_comm (E.weight.level _ _)]
  exact congrArg (m y * ·) (h η (p y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
