module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Past
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Mirror
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! A simultaneous translation towards the mirror can only increase a fixed-position
moment of the prediction, slow/cap.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Mirror Stiffness.Markov
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p t : ℤ} {R k q : ℕ}

theorem slide_slide (t u : ℤ) (x : Site) : slide t (slide u x) = slide (u+t) x := by
  funext a
  fin_cases a <;> simp [slide,add_assoc]

theorem joint_shift {ι : Type} [DecidableEq ι]
    (hν : IsReflectionPositiveState ν.toMeasure) (t : ℤ) (x : ι → Site) (B : Finset ι) :
    Tensor.cumulant (state ν.toMeasure) (fun a => signalAt i j ν R (slide t (x a))) B =
      Tensor.cumulant (state ν.toMeasure) (fun a => signalAt i j ν R (x a)) B := by
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun A _ => ?_)
  simp only [← signal_move]
  exact Ratio.Trace.Shift.integral_preserving (Ratio.Trace.Shift.stationary hν (Mirror.axis t))
    (continuous_finsetProd A fun a _ => signal_continuous i j ν R (x a))

theorem appell_shift (hν : IsReflectionPositiveState ν.toMeasure) (t : ℤ) (x : Fin k → Site)
    (σ : SpinConfiguration N) :
    appellAt i j ν R (fun a => slide t (x a)) σ =
      appellAt i j ν R x (Cumulant.Model.move (Mirror.axis t) σ) := by
  have he := funext (joint_shift (i := i) (j := j) (R := R) hν t x)
  rw [appellAt, appellAt, Tensor.appell, Tensor.appell, he]
  simp only [Tensor.corrected, signal_move]

theorem past_shift (hν : IsReflectionPositiveState ν.toMeasure) (p t : ℤ)
    (x : Fin k → Site) :
    appellPast i j ν R (p+t) (fun a => slide t (x a)) =ᵐ[ν.toMeasure]
      fun σ => appellPast i j ν R p x (Cumulant.Model.move (Mirror.axis t) σ) := by
  have hp : MeasurePreserving (reindex (N := N) (Equiv.addRight (Mirror.axis t))) ν.toMeasure ν.toMeasure :=
    Ratio.Trace.Shift.stationary hν _
  have he (y : Site) : (Equiv.addRight (Mirror.axis t)) y ∈ {z : Site | z 0 ≤ p+t} ↔
      y ∈ {z : Site | z 0 ≤ p} := by
    change y 0 + t ≤ p+t ↔ y 0 ≤ p
    omega
  have hF := (appell_continuous (i := i) (j := j) (ν := ν) (R := R) x).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  refine Filter.EventuallyEq.trans (condExp_congr_ae ?_) (condExp_reindex _ hp he hF)
  exact Filter.Eventually.of_forall (appell_shift hν t x)

theorem cond_moment {Ω : Type} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → ℝ} (hm : m ≤ m₀) (hq : 1 ≤ q) (hF : MemLp F q μ) :
    (∫ ω, |μ[F | m] ω| ^ q ∂μ) ≤ ∫ ω, |F ω| ^ q ∂μ := by
  have hq' : q ≠ 0 := by omega
  have hi : Integrable (fun ω => ‖F ω‖^(q:ℝ)) μ := by
    simpa only [Real.rpow_natCast] using hF.integrable_norm_pow hq'
  have he := Integrable.norm_condExp_rpow_le (f := F) (m := m) (by exact_mod_cast hq : (1:ℝ) ≤ q) hi
  have hm' := (hF.condExp (m := m) (by exact_mod_cast hq)).integrable_norm_pow hq'
  simp only [Real.rpow_natCast,Real.norm_eq_abs] at he hm'
  exact (integral_mono_ae hm' integrable_condExp he).trans_eq (integral_condExp hm)

theorem past_moment_mono (p : ℤ) (ht : 0 ≤ t) (hq : 1 ≤ q) (x : Fin k → Site) :
    (∫ σ, |appellPast i j ν R p x σ| ^ q ∂ν.toMeasure) ≤
      ∫ σ, |appellPast i j ν R (p+t) x σ| ^ q ∂ν.toMeasure := by
  have hm : past N p ≤ past N (p+t) := CenterPlane.observed_mono
    (fun y (hy : y 0 ≤ p) => hy.trans (by omega : p ≤ p+t))
  have hf : MemLp (appellPast i j ν R (p+t) x) q ν.toMeasure :=
    MemLp.condExp (by exact_mod_cast hq) ((appell_continuous x).memLp_of_hasCompactSupport
      (.of_compactSpace _))
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (cond_moment (Screen.past_le p) hq hf)
  filter_upwards [condExp_condExp_of_le (f := appellAt i j ν R x) (μ := ν.toMeasure)
    hm (Screen.past_le (p+t))] with σ hσ
  simp only [appellPast,hσ]

/-- Moment of the prediction at a single table of positions. -/
def forecast (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R q : ℕ) (p : ℤ)
    (x : Fin k → Site) : ℝ :=
  (∫ σ, |appellPast i j ν R p x σ| ^ q ∂ν.toMeasure) ^ (1/(q:ℝ))

theorem forecast_nonneg (x : Fin k → Site) : 0 ≤ forecast i j ν R q p x :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

theorem forecast_slide (hν : IsReflectionPositiveState ν.toMeasure) (p : ℤ)
    (ht : 0 ≤ t) (hq : 1 ≤ q) (x : Fin k → Site) :
    forecast i j ν R q p (fun a => slide t (x a)) ≤ forecast i j ν R q p x := by
  have hp : MeasurePreserving (reindex (N := N) (Equiv.addRight (Mirror.axis t))) ν.toMeasure ν.toMeasure :=
    Ratio.Trace.Shift.stationary hν _
  have he := (reindex (N := N) (Equiv.addRight (Mirror.axis t))).continuous.measurableEmbedding
    (Function.LeftInverse.injective (reindex_symm _))
  refine Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_ (by positivity)
  refine (past_moment_mono p ht hq _).trans_eq ?_
  refine Eq.trans ?_ (hp.integral_comp he (fun σ => |appellPast i j ν R p x σ|^q))
  refine integral_congr_ae ?_
  filter_upwards [past_shift (R := R) (i := i) (j := j) hν p t x] with σ hσ
  rw [hσ]
  rfl

theorem forecast_back (hν : IsReflectionPositiveState ν.toMeasure) (p : ℤ)
    (ht : 0 ≤ t) (hq : 1 ≤ q) (x : Fin k → Site) :
    forecast i j ν R q p x ≤ forecast i j ν R q p (fun a => slide (-t) (x a)) := by
  simpa only [slide_slide,neg_add_cancel,slide_zero] using
    forecast_slide (i := i) (j := j) (R := R) hν p ht hq (fun a => slide (-t) (x a))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
