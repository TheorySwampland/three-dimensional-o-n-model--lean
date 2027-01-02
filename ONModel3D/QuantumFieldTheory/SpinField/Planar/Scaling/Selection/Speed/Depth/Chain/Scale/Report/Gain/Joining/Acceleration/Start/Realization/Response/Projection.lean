module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Actual

/-! The actual velocity can be contracted after sampling the full weighted integral, against any real linear probe of the jet. -/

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

set_option maxHeartbeats 3200000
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
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {q : Y → Flow.Sphere} (hq : Measurable q) {m : Y → ℝ}
    {w : Flow.Family} (E : F.Quantity o (Frame.Place d)) (he : E.weight = F.placed d)
    (hm : Integrable (fun y => m y * F.diagram.level η (pad w (q y))) ν)
local notation "H₀" => Joint.Density.atPlace η ξ D M (π₀) z E
local notation "f₀" => (fun (i : Fin d) (y : Y) => (w,q y,i))
local notation "σ₀" => Joint.Density.scalar o η ξ E
local notation "Z₀" => (fun i x => ∫ y, m y * σ₀ (f₀ i y) x ∂ν)

theorem scalar_sum {f : Fin d → Y → ℝ} (x : Fin d → ℝ)
    (hf : ∀ i, Integrable (fun y => m y * f i y) ν) :
    (∑ i, x i * (∫ y, m y * f i y ∂ν)) =
      ∫ y, m y * (∑ i, x i * f i y) ∂ν := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hf i).const_mul (x i))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..

include hx hb hq he hm

theorem placed_analytic (i : Fin d) :
    AnalyticAt ℝ (Z₀ i) 0 ∧ ∀ᶠ x in 𝓝 0, Integrable (fun y => m y * σ₀ (f₀ i y) x) ν := by
  have hf : Measurable (f₀ i) := measurable_const.prodMk (hq.prodMk measurable_const)
  refine integral_analytic hx hb hf E ?_
  rw [he]
  exact hm

theorem placed_read (D : Fin d → MvPowerSeries (Fin d) ℝ) (M : ℕ)
    (i : Fin d) (μ : Module.Dual ℝ (Separated.Quotient D M)) :
    Integrable (fun y => m y * μ (Joint.Density.read o η ξ D M E (f₀ i y))) ν ∧
      μ (Letter.Period.Magnetic.Germ.sample D M (Z₀ i)) =
        ∫ y, m y * μ (Joint.Density.read o η ξ D M E (f₀ i y)) ∂ν := by
  have hf : Measurable (f₀ i) := measurable_const.prodMk (hq.prodMk measurable_const)
  refine integral_read hx hb hf E ?_ D M μ
  rw [he]
  exact hm

theorem placed_row {J : Type} [CommRing J] [Algebra ℝ J]
    (π : Joint.Density.Reading (Separated.Quotient D M) J) (t : Fin d → J) (μ : Module.Dual ℝ J) :
    Integrable (fun y => m y * μ (Joint.Density.atPlace η ξ D M π t E (w,q y))) ν ∧
    μ (Joint.Density.row π t
      (fun i => Letter.Period.Magnetic.Germ.sample D M (Z₀ i))) =
      ∫ y, m y * μ (Joint.Density.atPlace η ξ D M π t E (w,q y)) ∂ν := by
  simp only [Joint.Density.atPlace]
  exact Joint.Density.row_integral (R := Separated.Quotient D M) (J := J)
    (I := Fin d) (ν := ν) (g := m) π t
    (p := fun y i => Joint.Density.read o η ξ D M E (w,q y,i))
    (v := fun i => Letter.Period.Magnetic.Germ.sample D M (Z₀ i))
    (placed_read hx hb hq E he hm D M) μ

include hγ h₀ hφ hv hz in
theorem placed_integral :
    ∃ B : Jet ℂ n,
      Matches (fun τ => ∫ y, m y * (∑ i, v τ i * E.form (R₀ τ) (w,q y,i)) ∂ν) B ∧
      ∀ μ : Module.Dual ℝ (Jet ℂ n), Integrable (fun y => m y * μ (H₀ (w,q y))) ν ∧
        μ B = ∫ y, m y * μ (H₀ (w,q y)) ∂ν := by
  let Z := fun i => Letter.Period.Magnetic.Germ.sample D M (Z₀ i)
  refine ⟨Joint.Density.row (π₀) z Z,?_,?_⟩
  · have ha := placed_analytic hx hb hq E he hm
    have h₁ := direction hn hγ h₀ hφ hv hz (f := Z₀) (fun i => (ha i).1)
    have ht := hγ.continuousAt.tendsto
    rw [h₀] at ht
    refine h₁.congr (ht.eventually (eventually_all.mpr fun i => (ha i).2)
      |>.mono fun τ hτ => ?_) rfl
    exact scalar_sum (m := m) (ν := ν) (f := fun i y => σ₀ (f₀ i y) (γ τ)) (v τ) hτ
  exact placed_row hx hb hq E he hm (π₀) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
