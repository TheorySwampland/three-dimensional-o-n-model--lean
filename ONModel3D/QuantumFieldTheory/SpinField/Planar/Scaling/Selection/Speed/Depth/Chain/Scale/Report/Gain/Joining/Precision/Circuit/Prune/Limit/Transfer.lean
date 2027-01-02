module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Replace
import Mathlib.Tactic.Linarith

/-! Allow an arbitrary lower bound on every replacement index. The new test widths are independent of the observation scale sent to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset Network.Flow
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word)
open Meet.Calibration (enlarge)
open Product (Markov Spot Squares)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ t D K₁ c : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A I : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {i j : I} {S : Finset I} {ψ : RealTest} {Q : FieldLaw 2}
    {w : I → Mark.Leg} {M N : ℕ} {v : Mark.Leg}
    {H : Field 2 → ℝ} {Z : ℕ → Field 2 → ℝ}
local notation "P₀" => μ.toMeasure

def polished (ψ : RealTest) (δ : ℝ) (w : I → Mark.Leg) [Fintype I]
    (u : I → ℕ) (ω : Field 2) :=
  ∏ i, ordinaryAt ψ δ (w i) (u i) ω

def observed (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (w : I → Mark.Leg) [Fintype I] (n : ℕ) (ω : Field 2) :=
  ∏ i, narrow μ V δ ℓ c (w i) n ω

variable [Fintype I]

theorem Sample.selection (h : Sample μ V δ ℓ K ψ)
    (hc : 0 < c) (hw : disjoint c w)
    (hp : Powers μ.toMeasure H) (he : Exterior c w H)
    (hz : ∀ n, Measurable (Z n)) (hb : ∀ n ω, |Z n ω| ≤ 1)
    (hu : ∀ n, Exterior c w (Z n)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : I → ℕ, (∀ i, N ≤ u i) ∧ ∀ᶠ n in atTop,
      |(∫ ω, H ω * (observed μ V δ ℓ c w n ω * Z n ω) ∂μ.toMeasure) -
        (∫ ω, H ω * (polished ψ δ w u ω * Z n ω) ∂μ.toMeasure)| ≤ ε := by
  obtain ⟨M,hM⟩ := (eventually_all.mpr fun i => fine hc (w i)).exists
  have hh := h.weighted hc hw hM hp he (Z := fun n => Z (M+n))
    (fun n => hz _) (fun n => hb _) (fun n => hu _)
  obtain ⟨u,hu',k,hk⟩ := (show ∃ u : I → ℕ, (∀ i, N ≤ u i) ∧ ∃ k, ∀ n ≥ k,
      |(∫ ω, H ω * ((∏ i, reading μ V δ ℓ c w M i n ω) * Z (M+n) ω) ∂μ.toMeasure) -
        (∫ ω, H ω * ((∏ i, tests ψ δ w M i (u i) ω) * Z (M+n) ω) ∂μ.toMeasure)| ≤ ε from by
    obtain ⟨u,hu,hk⟩ := hh.select N hε
    exact ⟨u,hu,eventually_atTop.mp hk⟩)
  refine ⟨fun i => M+u i,fun i => (hu' i).trans (Nat.le_add_left ..),?_⟩
  filter_upwards [eventually_ge_atTop (M+k)] with n hn
  specialize hk (n-M) (by omega)
  simp only [reading,tests,Nat.add_sub_of_le (show M ≤ n by omega)] at hk
  exact hk

theorem Sample.observed_limit (h : Sample μ V δ ℓ K ψ)
    (hc : 0 < c) (hw : disjoint c w)
    (hp : Powers μ.toMeasure H) (he : Exterior c w H) {Y : ℝ}
    (hv : ∀ ε > (0:ℝ), ∃ N, ∀ u : I → ℕ, (∀ i, N ≤ u i) →
      |(∫ ω, H ω * polished ψ δ w u ω ∂μ.toMeasure) - Y| ≤ ε) :
    Tendsto (fun n => ∫ ω, H ω * observed μ V δ ℓ c w n ω ∂μ.toMeasure)
      atTop (𝓝 Y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hx := div_pos hε (by norm_num : (0:ℝ) < 3)
  obtain ⟨N,hN⟩ := hv _ hx
  obtain ⟨u,hu,ha⟩ := h.selection hc hw hp he (Z := fun _ _ => 1)
    (fun _ => measurable_const) (fun _ _ => (abs_one).le)
    (fun _ _ => measurable_const) N hx
  simp only [mul_one] at ha
  filter_upwards [ha] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le _ (∫ ω, H ω * polished ψ δ w u ω ∂μ.toMeasure) _) ?_
  linarith only [hn,hN u hu,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
