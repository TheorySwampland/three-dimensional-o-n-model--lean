module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ordinary mixed limit allows an unbounded magnetic product
on the external side. Its actual lattice fourth moment stays bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Infrared.Moving
open Planar.Recovery.Layer.Match.Sphere (Row)
open Stress.Shear
open Stress.Multiple.Expansion.Window (Block placeTest)
open Stress.Fixed.Construction
open Posterior (clip_error_sq clip_test)
open Uniqueness.Rank.Radial.Wall (RealizesRow)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Q : FieldLaw 2}

private def fieldRow (S : LatticeFamily) (b : Length.Band) (a z : Spacing) : FieldLaw 2 :=
  unitLaw (law (XY.freeState b) S (fun _ => z) a)

private theorem fieldRow_limit (h : Realization S b a z Q) :
    HasFieldLimit atTop (fun k => fieldRow S (b k) (a k) (z k)) (unitLaw Q) :=
  fieldLimit_map_smul h.field (tendsto_const_nhds (x := Real.sqrt 2))

private theorem integral_fieldRow (hS : IsRawField S) (b : Length.Band) (a z : Spacing)
    {G : Field 2 → ℝ} (hG : Continuous G) :
    (∫ ω, G ω ∂(fieldRow S b a z).toMeasure) =
      ∫ σ, G (Real.sqrt 2 • (z.val • S a σ)) ∂(XY.freeState b).toMeasure := by
  rw [fieldRow,unitLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_const_smul _).aemeasurable hG.aestronglyMeasurable,
    law,ProbabilityMeasure.toMeasure_map]
  exact integral_map ((lattice_scaled hS (fun _ => z)) a).1.aemeasurable
    (hG.comp (continuous_const_smul (Real.sqrt 2))).aestronglyMeasurable

private theorem append_self {n : ℕ} (f : Fin n → SpinTest 2) (ω : Field 2) :
    (∏ i, ω (Fin.append f f i)) = (∏ i, ω (f i))^2 := by
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,sq]

theorem word_fourth_limit (h : Realization S b a z Q) (hS : IsRawField S) (A : Block) :
    Tendsto (fun k => ∫ σ, (sample hS (a k) (z k) (word A) σ)^4 ∂(XY.freeState (b k)).toMeasure)
      atTop (𝓝 (∫ ω, (word A).apply ω ^ 4 ∂(unitLaw Q).toMeasure)) := by
  let g := Fin.append A.tests A.tests
  let f := Fin.append g g
  have he (ω : Field 2) : (∏ i, ω (f i)) = (word A).apply ω ^ 4 := by
    rw [show f = Fin.append g g from rfl,append_self]
    rw [show g = Fin.append A.tests A.tests from rfl,append_self,← pow_mul]
    rfl
  have ht := ((fieldRow_limit h).2 _ f).2.2
  simp only [mixedMoment,he] at ht
  exact ht.congr fun k =>
    integral_fieldRow hS (b k) (a k) (z k) ((word A).continuous_apply.pow 4)

theorem word_fourth_bounded (h : Realization S b a z Q) (hS : IsRawField S) (A : Block) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop,
      (∫ σ, (sample hS (a k) (z k) (word A) σ)^4 ∂(XY.freeState (b k)).toMeasure) ≤ C := by
  let L := ∫ ω, (word A).apply ω ^ 4 ∂(unitLaw Q).toMeasure
  exact ⟨|L|+1,by positivity,
    (word_fourth_limit h hS A).eventually_le_const ((le_abs_self L).trans_lt (lt_add_one _))⟩

private theorem clipped_product_error {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F Y : Ω → ℝ} {C M : ℝ} (hF : Continuous F) (hb : ∀ x, |F x| ≤ C)
    (hY : Continuous Y) (hs : Integrable (fun x => (Y x)^2) μ) (hM : 0 < M) :
    |(∫ x, F x * Y x ∂μ) - ∫ x, F x * Trim.clip M (Y x) ∂μ| ≤
      C * ((∫ x, (Y x)^2 ∂μ) / M) := by
  have hb' : ∀ᵐ x ∂μ, ‖F x‖ ≤ C :=
    ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hb x)
  have hi : Integrable Y μ :=
    ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hs).integrable (by norm_num)
  have hc := ((clip_test hM.le).comp hY.measurable).integrable μ
  have h₁ : Integrable (fun x => F x * Y x) μ := hi.bdd_mul hF.aestronglyMeasurable hb'
  have h₂ : Integrable (fun x => F x * Trim.clip M (Y x)) μ := hc.bdd_mul hF.aestronglyMeasurable hb'
  rw [← integral_sub h₁ h₂]
  calc
    _ ≤ ∫ x, |F x * Y x - F x * Trim.clip M (Y x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * ((Y x)^2 / M) ∂μ := by
      refine integral_mono (h₁.sub h₂).abs ((hs.div_const _).const_mul _) fun x => ?_
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hb x) (clip_error_sq hM _) (abs_nonneg _) ((abs_nonneg _).trans (hb x))
    _ = _ := by rw [integral_const_mul,integral_div]

private theorem mixed_limit (h : Realization S b a z Q) (p : Expansion) (Δ : ℝ) (r : Spacing)
    (A : Block) :
    let X := (row p).shrink Δ r
    Tendsto (fun k => Row.pair (fieldRow S (b k) (a k) (z k)) X (word A)) atTop
      (𝓝 (Row.pair (unitLaw Q) X (word A))) := by
  let X := (row p).shrink Δ r
  let Y := word A
  let C := 1 + ∑ B ∈ p.support, |p B|
  have hC : 0 < C := by dsimp [C]; positivity
  have hb (ω : Field 2) : |X.apply ω| ≤ C :=
    (row_bound p (placeTest Δ r 0) ω).trans (le_add_of_nonneg_left zero_le_one)
  let μ := unitLaw Q
  let μk k := fieldRow S (b k) (a k) (z k)
  let f := Fin.append A.tests A.tests
  have he (ω : Field 2) : (∏ i, ω (f i)) = Y.apply ω ^ 2 := append_self A.tests ω
  have ht := (fieldRow_limit h).2 _ f
  let L := ∫ ω, Y.apply ω ^ 2 ∂μ.toMeasure
  let N := |L| + 1
  have hN : 0 < N := by dsimp [N]; positivity
  simp only [mixedMoment,he] at ht
  have hY : Integrable (fun ω => Y.apply ω ^ 2) μ.toMeasure := ht.1
  have hYk (k : ℕ) : Integrable (fun ω => Y.apply ω ^ 2) (μk k).toMeasure := ht.2.1 k
  have hNk : ∀ᶠ k in atTop, (∫ ω, Y.apply ω ^ 2 ∂(μk k).toMeasure) ≤ N :=
    ht.2.2.eventually_le_const ((le_abs_self L).trans_lt (lt_add_one _))
  change Tendsto (fun k => Row.pair (μk k) X Y) atTop (𝓝 (Row.pair μ X Y))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let T := 4*C*N/ε
  have hT : 0 < T := by dsimp [T]; positivity
  have hscale : C * (N/T) = ε/4 := by
    dsimp [T]
    field_simp [hε.ne',hC.ne',hN.ne']
  let G : Field 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => X.apply ω * Trim.clip T (Y.apply ω))
    (X.continuous_apply.mul (continuous_const.min (continuous_const.max Y.continuous_apply)))
    (C*T) fun ω => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hb ω) ((clip_test hT.le).2 _) (abs_nonneg _) hC.le
  have hG := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (fieldRow_limit h).1 G
  have hlim := Metric.tendsto_nhds.mp hG (ε/4) (by positivity)
  filter_upwards [hlim,hNk] with k hk hk'
  have htail (ν : FieldLaw 2) (hi : Integrable (fun ω => Y.apply ω ^ 2) ν.toMeasure)
      (hN' : (∫ ω, Y.apply ω ^ 2 ∂ν.toMeasure) ≤ N) :
      |Row.pair ν X Y - ∫ ω, G ω ∂ν.toMeasure| ≤ ε/4 :=
    (clipped_product_error ν.toMeasure X.continuous_apply hb Y.continuous_apply hi hT).trans
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN' hT.le) hC.le).trans_eq hscale)
  have h₁ := htail (μk k) (hYk k) hk'
  have h₂ := htail μ hY ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
  change dist (Row.pair (μk k) X Y) (Row.pair μ X Y) < ε
  rw [Real.dist_eq] at hk ⊢
  have ha := abs_sub_le (Row.pair (μk k) X Y) (∫ ω, G ω ∂(μk k).toMeasure) (Row.pair μ X Y)
  have hb' := abs_sub_le (∫ ω, G ω ∂(μk k).toMeasure) (∫ ω, G ω ∂μ.toMeasure) (Row.pair μ X Y)
  rw [abs_sub_comm (∫ ω, G ω ∂μ.toMeasure) (Row.pair μ X Y)] at hb'
  linarith only [ha,hb',hk,h₁,h₂,hε]

theorem mixed_word_scaled (h : Realization S b a z Q) (hS : IsRawField S)
    (hr : FirstZero.RegularLaw (unitLaw Q)) (p : Expansion) (Δ : ℝ) (r : Spacing)
    {u : Net.Space (unitLaw Q)} (hu : RealizesRow ((row p).shrink Δ r) u) (A : Block) :
    Tendsto (fun k => ∫ σ, evaluate hS (scaledMesh r (a k)) (scaledUnit Δ r (z k)) p σ *
      sample hS (a k) (z k) (word A) σ ∂(XY.freeState (b k)).toMeasure) atTop
      (𝓝 ⟪u,Net.Window.raw hr.products A⟫_ℝ) := by
  have hv : RealizesRow (word A) (Net.Window.raw hr.products A) :=
    Net.Law.product_ae hr.products A.tests
  rw [hu.inner hv]
  refine (mixed_limit h p Δ r A).congr fun k => ?_
  rw [evaluate_eq_sample,sample_scale hS _ _ (row_compact p) Δ r]
  exact integral_fieldRow hS (b k) (a k) (z k)
    (((row p).shrink Δ r).continuous_apply.mul (word A).continuous_apply)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
