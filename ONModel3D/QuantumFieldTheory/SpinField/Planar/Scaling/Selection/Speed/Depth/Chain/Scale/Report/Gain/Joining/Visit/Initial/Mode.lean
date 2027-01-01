module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the wave series using only exponential square integrability of the inserted compact test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Metric Critical
open Flow.Slot (Local Mass point)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open Packing (Points cube)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    {g : Layout F u q} {η : Wide} {Y : A → Mass F u} {T : Reader A}

open Filter

variable {f : SpinTest 2}

theorem wave_moment (hm : Bounded q μ) (hZ : MemLp Z 2 μ.toMeasure)
    (hf : Supported q f) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    HasSum (fun k : ℕ => phase a k / k.factorial * ∫ ω, (ω f)^k * Z ω ∂μ.toMeasure)
      (∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure) := by
  let b (k : ℕ) (ω : Field 2) := |ω f|^k / k.factorial * |Z ω|
  have hb (ω) : HasSum (fun k => b k ω) (Real.exp |ω f| * |Z ω|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp |ω f|).mul_right _
  have hi : Integrable (fun ω => ∑' k, b k ω) μ.toMeasure := by
    simp_rw [fun ω => (hb ω).tsum_eq]
    exact (hm.exponential _ hf).integrable_mul hZ.abs
  let F (k : ℕ) (ω : Field 2) := phase a k / k.factorial * (ω f)^k * Z ω
  have hu (k) : AEStronglyMeasurable (F k) μ.toMeasure :=
    (aestronglyMeasurable_const.mul ((continuous_eval_const f).pow k).aestronglyMeasurable).mul
      hZ.aestronglyMeasurable
  have hs : HasSum (fun k => ∫ ω, F k ω ∂μ.toMeasure)
      (∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure) := by
    refine hasSum_integral_of_dominated_convergence b hu (fun k => .of_forall fun ω => ?_)
      (.of_forall fun ω => (hb ω).summable) hi
      (.of_forall fun ω => (wave_series a (ω f)).mul_right _)
    simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (phase_le ha k) (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
    ring
  refine hs.congr_fun fun k => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => (mul_assoc _ _ _).symm)

namespace External

variable (h : External g η d μ L Z)
include h

theorem power (hf : Supported q f) (k : ℕ) :
    (∑ c : Fin k → Fin 2, ∫ x, g.reading η (fun j => ⇑(channels f j)) d L c x
      ∂Measure.pi (fun _ => cube)) = ∫ ω, (ω f)^k * Z ω ∂μ.toMeasure := by
  have hs (j) : tsupport ⇑(channels f j) ⊆ closedBall 0 q :=
    (tsupport_projectTest_subset (N := 2) j f).trans hf
  let t (c : Fin k → Fin 2) (i : Fin k) : SpinTest 2 :=
    componentTest (c i) (channels f (c i))
  simp_rw [fun c => h.pair k c (channels f) hs]
  erw [← integral_finsetSum _ (fun c _ =>
    (memLp_product h.bounded.products (t c)).integrable_mul h.moment)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change (∑ c, (∏ i, ω (t c i)) * Z ω) = (ω f)^k * Z ω
  rw [← sum_mul]
  refine congrArg (· * Z ω) ?_
  have he : ω f = ∑ j : Fin 2, ω (componentTest j (channels f j)) := by
    rw [← map_sum]
    exact congrArg ω (sum_component_project f).symm
  rw [he]
  simpa only [prod_const,card_univ,Fintype.card_fin] using (Fintype.prod_sum (κ := fun _ : Fin k => Fin 2)
    (fun _ j => ω (componentTest j (channels f j)))).symm

theorem series (hf : Supported q f) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    HasSum (fun k : ℕ => phase a k / k.factorial *
      ∑ c : Fin k → Fin 2, ∫ x, g.reading η (fun j => ⇑(channels f j)) d L c x
        ∂Measure.pi (fun _ => cube))
      (∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure) := by
  simp_rw [h.power hf]
  exact wave_moment h.bounded h.moment hf ha

end External

theorem mode (g : Layout F u q) (η : Wide)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hu : 2*(Δ+2*σ)<3) (hs : Placement.loss F η.val ≤ σ)
    {f : SpinTest 2} (hf : Supported q f) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∃ Y : ℝ → Mass F u, AnalyticAt ℝ Y Δ ∧
      ∀ d, |d-Δ| ≤ σ → ∀ μ L Z, External g η d μ L Z →
        N.eval _ (Y d) L = ∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure := by
  obtain ⟨Y,hY,he⟩ := g.initial η hσ hΔ hu hs (fun j => ⇑(channels f j))
    (fun j => (channels f j).continuous) (phase a) (phase_le ha)
  exact ⟨Y,hY,fun d hd μ L Z h => (he d hd L).unique (h.series hf ha)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
