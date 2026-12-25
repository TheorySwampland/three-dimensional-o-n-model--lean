module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Power
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of the mean in the remaining squared radii and its Bochner integrals
against the measure of the bridges, traceaxis/active.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal ComplexConjugate InnerProductSpace
open StatisticalMechanics.LeeYang (mean partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (labels table value)
open QuantumFieldTheory.SpinField.Critical.Charge
  (coord continuous_coord Transverse spinProj continuous_spinProj)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {k : ℕ}
  {u v : E → I} {J : E → ℝ} {G : (I → Transverse i j) → ℝ} {P M : Multiset (I → ℝ)}

omit [Fintype E] in
theorem continuous_shaded (i j : Fin N) (P M : Multiset (I → ℝ)) :
    Continuous fun p : (I → ℝ) × (I → Spin N) =>
      labels i j (P.map (shade p.1)) (M.map (shade p.1)) p.2 := by
  have hv (f : I → ℝ) : Continuous fun p : (I → ℝ) × (I → Spin N) =>
      value i j (shade p.1 f) p.2 := by
    refine continuous_finsetSum _ fun x _ => ?_
    exact (Complex.continuous_ofReal.comp
      ((((continuous_apply x).comp continuous_fst).sqrt).mul continuous_const)).mul
        ((continuous_coord i j).comp ((continuous_apply x).comp continuous_snd))
  simp only [labels, Multiset.map_map, Function.comp_def]
  exact (Product.continuous_multiset P hv).mul
    (Product.continuous_multiset M fun f => Complex.continuous_conj.comp (hv f))

omit [Fintype I] in
theorem continuous_dimmed (N : ℕ+) (u v : E → I) (J : E → ℝ) :
    Continuous fun p : (I → ℝ) × (I → Spin N) => exchange u v (dim u v J p.1) p.2 := by
  refine continuous_finsetSum _ fun e _ => ?_
  have hq (x : I) : Continuous fun p : (I → ℝ) × (I → Spin N) => √(p.1 x) :=
    ((continuous_apply x).comp continuous_fst).sqrt
  have hs (x : I) : Continuous fun p : (I → ℝ) × (I → Spin N) => (p.2 x).val :=
    continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)
  exact ((continuous_const.mul (hq _)).mul (hq _)).mul ((hs _).inner (𝕜 := ℝ) (hs _))

theorem continuous_average {F : (I → ℝ) × (I → Spin N) → ℝ} (hF : Continuous F) :
    Continuous fun q => ∫ σ, F (q, σ) ∂LeeYang.prior I N := by
  have h := continuous_parametric_integral_of_continuous (μ := LeeYang.prior I N)
    (f := fun q σ => F (q, σ)) hF isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- The mean depends continuously on the remaining squared radii. -/
theorem continuous_level (hG : Continuous G) (P M : Multiset (I → ℝ)) :
    Continuous fun q => level u v J i j q G P M := by
  have he := (continuous_dimmed N u v J).rexp
  have ht : Continuous fun p : (I → ℝ) × (I → Spin N) =>
      fun x => √(p.1 x) • (spinProj i j (p.2 x)).val :=
    continuous_pi fun x => (((continuous_apply x).comp continuous_fst).sqrt).smul
      (continuous_subtypeVal.comp ((continuous_spinProj i j).comp
        ((continuous_apply x).comp continuous_snd)))
  refine (continuous_average (((Complex.continuous_re.comp (continuous_shaded i j P M)).mul
    (hG.comp ht)).mul he)).div (continuous_average he) fun q => ?_
  exact (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := dim u v J q) N)).ne'

theorem level_sub {G' : (I → Transverse i j) → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (q : I → ℝ) : level u v J i j q (fun τ => G τ - G' τ) P M =
      level u v J i j q G P M - level u v J i j q G' P M := by
  have hi {G : (I → Transverse i j) → ℝ} (hG : Continuous G) : Integrable (fun σ : I → Spin N =>
      (labels i j (P.map (shade q)) (M.map (shade q)) σ).re *
        G (fun x => √(q x) • (spinProj i j (σ x)).val) *
          Real.exp (exchange u v (dim u v J q) σ)) (LeeYang.prior I N) := by
    have ht : Continuous fun σ : I → Spin N => fun x => √(q x) • (spinProj i j (σ x)).val :=
      continuous_pi fun x => (continuous_const_smul _).comp
        (continuous_subtypeVal.comp ((continuous_spinProj i j).comp (continuous_apply x)))
    exact (((Complex.continuous_re.comp (Product.continuous_labels i j _ _)).mul
      (hG.comp ht)).mul (continuous_exchange (u := u) (v := v)
        (J := dim u v J q) N).rexp).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [level, level, level, mean, mean, mean, ← sub_div, ← integral_sub (hi hG) (hi hG')]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun σ => ?_))
  ring

variable [DecidableEq I] {f h : Fin k → I → ℝ}

theorem bridges_finite (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) :
    IsFiniteMeasure (bridges (graph u v J hJ) i j f h) := by
  have hb := bridges_le (u := u) (v := v) (G := fun _ => 1) (P := 0) (M := 0) f h hij hJ
    continuous_const (fun _ => zero_le_one) hf hh (by simp) (by simp)
  simp only [level_unit, ENNReal.ofReal_one, lintegral_one] at hb
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top⟩

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem measurable_left (k : ℕ) :
    Measurable fun T : Fin k → I → ℝ => (1 : I → ℝ) - total T :=
  measurable_const.sub (measurable_total k)

/-- The means at the remaining radii are integrable. -/
theorem level_integrable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    Integrable (fun T => level u v J i j (1 - total T) G P M)
      (bridges (graph u v J hJ) i j f h) := by
  refine ⟨((continuous_level hG P M).measurable.comp (measurable_left k)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact (bridges_le f h hij hJ hG h₀ hf hh hP hM).trans_lt ENNReal.ofReal_lt_top
  · filter_upwards [bridges_support (i := i) (j := j) (graph u v J hJ) f h] with T hT
    exact level_nonneg hij hJ (fun x => (sub_pos.mpr (hT.2 x)).le) hG h₀ hP hM

theorem level_ofReal (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    ENNReal.ofReal (∫ T, level u v J i j (1 - total T) G P M ∂bridges (graph u v J hJ) i j f h) =
      ∫⁻ T, ENNReal.ofReal (level u v J i j (1 - total T) G P M)
        ∂bridges (graph u v J hJ) i j f h := by
  refine ofReal_integral_eq_lintegral_ofReal (level_integrable hij hJ hG h₀ hf hh hP hM) ?_
  filter_upwards [bridges_support (i := i) (j := j) (graph u v J hJ) f h] with T hT
  exact level_nonneg hij hJ (fun x => (sub_pos.mpr (hT.2 x)).le) hG h₀ hP hM

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
