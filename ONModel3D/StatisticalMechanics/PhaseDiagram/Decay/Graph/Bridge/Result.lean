module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Visit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Real

/-! Designated ordinary bridges and their actual times on a finite ferromagnetic graph
with an arbitrary number of components, traceaxis/active.md, reconnect/transverse.md and
reconnect/pin.md (3), (4). A bridge counts with the two-point function of the planar
charge, `table {f} {h}`. The squared radius left at `x` is `1 - ∑ l, T l x`, and `level` is
the mean of the model with these squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Result

open MeasureTheory Set
open scoped ENNReal
open StatisticalMechanics.LeeYang (mean)
open LayerBridge.Capacity (exchange)
open Product (labels table)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse spinProj)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N} {k : ℕ}
  {u v : E → I} {J : E → ℝ} {f h : Fin k → I → ℝ} {G : (I → Transverse i j) → ℝ}
  {P M : Multiset (I → ℝ)}

/-- The measure of the times of `k` bridges from `f l` to `h l`. -/
abbrev times (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (f h : Fin k → I → ℝ) :
    Measure (Fin k → I → ℝ) :=
  bridges (graph u v J hJ) i j f h

/-- The times are nonnegative and leave a positive squared radius everywhere. -/
theorem support (hJ : ∀ e, 0 ≤ J e) (f h : Fin k → I → ℝ) :
    ∀ᵐ T ∂times u v hJ i j f h, (∀ l, 0 ≤ T l) ∧ ∀ x, total T x < 1 :=
  bridges_support _ f h

/-- The measure of the bridges is finite. -/
theorem finite (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) :
    IsFiniteMeasure (times u v hJ i j f h) := bridges_finite hij hJ hf hh

/-- The remaining model under the bridges is one part of the table with their ends added. -/
theorem extract_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) :
    ∫ T, level u v J i j (1 - total T) G P M ∂times u v hJ i j f h ≤
      mean (exchange u v J) fun σ => (labels i j (ends f + P) (ends h + M) σ).re *
        G fun x => (spinProj i j (σ x)).val := by
  have hb := bridges_le (u := u) (v := v) f h hij hJ hG h₀ hf hh hP hM
  rw [← level_ofReal hij hJ hG h₀ hf hh hP hM] at hb
  have hn : ∀ {f : Fin k → I → ℝ} {P : Multiset (I → ℝ)}, (∀ l, 0 ≤ f l) → (∀ f ∈ P, 0 ≤ f) →
      ∀ p ∈ ends f + P, 0 ≤ p := fun hf hP p hp =>
    (Multiset.mem_add.mp hp).elim (ends_nonneg hf p) (hP p)
  refine (ENNReal.ofReal_le_ofReal_iff ?_).mp hb
  rw [← level_one]
  exact level_nonneg hij hJ zero_le_one hG h₀ (hn hf hP) (hn hh hM)

/-- With all negative ends in one window each of the `k !` pairings has the same weight. The
transverse reading may have any sign. -/
theorem extract_eq (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (hf : ∀ l, 0 ≤ f l)
    {W : I → ℝ} (hW : 0 ≤ W) :
    k.factorial * ∫ T, level u v J i j (1 - total T) G 0 0 ∂times u v hJ i j f (fun _ => W) =
      mean (exchange u v J) fun σ => (labels i j (ends f) (Multiset.replicate k W) σ).re *
        G fun x => (spinProj i j (σ x)).val := by
  have hw : ∀ _ : Fin k, 0 ≤ W := fun _ => hW
  have hz : ∀ f ∈ (0 : Multiset (I → ℝ)), 0 ≤ f := by simp
  have hp {G : (I → Transverse i j) → ℝ} (hG : Continuous G) (h₀ : 0 ≤ G) :
      k.factorial * ∫ T, level u v J i j (1 - total T) G 0 0 ∂times u v hJ i j f (fun _ => W) =
        level u v J i j 1 G (ends f) (Multiset.replicate k W) := by
    have hb := bridges_eq (u := u) (v := v) f hij hJ hG h₀ hf hW
    rw [← level_ofReal hij hJ hG h₀ hf hw hz hz, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← level_one] at hb
    refine (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) ?_) ?_).mp hb
    · refine integral_nonneg_of_ae ?_
      filter_upwards [support (i := i) (j := j) (u := u) (v := v) hJ f fun _ => W] with T hT
      exact level_nonneg hij hJ (fun x => (sub_pos.mpr (hT.2 x)).le) hG h₀ hz hz
    · exact level_nonneg hij hJ zero_le_one hG h₀ (ends_nonneg hf) fun p hp =>
        (Multiset.eq_of_mem_replicate hp).symm ▸ hW
  let A (τ : I → Transverse i j) : ℝ := max (G τ) 0
  let B (τ : I → Transverse i j) : ℝ := max (-G τ) 0
  have hA : Continuous A := hG.max continuous_const
  have hB : Continuous B := hG.neg.max continuous_const
  have hA₀ : 0 ≤ A := fun _ => le_max_right _ _
  have hB₀ : 0 ≤ B := fun _ => le_max_right _ _
  have hs : G = fun τ => A τ - B τ := funext fun τ => by
    rcases le_total 0 (G τ) with h | h
    · simp [A, B, h]
    · simp [A, B, h]
  rw [← level_one, hs, level_sub hA hB, ← hp hA hA₀, ← hp hB hB₀, ← mul_sub,
    ← integral_sub (level_integrable hij hJ hA hA₀ hf hw hz hz)
      (level_integrable hij hJ hB hB₀ hf hw hz hz)]
  simp only [level_sub hA hB]

/-- The mass of the bridges that end in one window; for one bridge it is `table {f} {W}`. -/
theorem mass (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) {W : I → ℝ} (hW : 0 ≤ W) :
    times u v hJ i j f (fun _ => W) univ =
      ENNReal.ofReal (table u v J i j (ends f) (Multiset.replicate k W) / k.factorial) :=
  bridges_mass hij hJ hf hW

/-- The mean time of one bridge, traceaxis/active.md (5). -/
theorem time (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {f h : I → ℝ} (hf : 0 ≤ f) (hh : 0 ≤ h) (x : I) :
    ∫⁻ T, ENNReal.ofReal (T 0 x) ∂times u v hJ i j (fun _ : Fin 1 => f) (fun _ => h) =
      ENNReal.ofReal (table u v J i j {f, h} {Pi.single x 1, Pi.single x 1} / 2) :=
  bridge_time hij hJ hf hh x

/-- The time at `x` of the first of several bridges is the measure of its cuts there: two
bridges from the old ends to `x`, whose times add up to the old time. -/
theorem cut (hJ : ∀ e, 0 ≤ J e) (f h : Fin (k + 1) → I → ℝ) (x : I)
    {A : (I → ℝ) × (Fin k → I → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, ENNReal.ofReal (T 0 x) * A (T 0, Fin.tail T) ∂times u v hJ i j f h =
      ∫⁻ T, A (T 0 + T 1, Fin.tail (Fin.tail T))
        ∂times u v hJ i j (cutStart f h) (cutFinish h x) := bridges_cut _ f h x hA

/-- The mean time of the first bridge in the presence of the remaining model. -/
theorem time_le (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    {f h : Fin (k + 1) → I → ℝ} (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) (x : I) :
    ∫⁻ T, ENNReal.ofReal (T 0 x) * ENNReal.ofReal (level u v J i j (1 - total T) G P M)
        ∂times u v hJ i j f h ≤
      ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (labels i j (ends (cutStart f h) + P) (ends (cutFinish h x) + M) σ).re *
          G fun x => (spinProj i j (σ x)).val) := bridges_time_le hij hJ hG h₀ hf hh hP hM x

/-- The ends of every bridge may be exchanged. -/
theorem swap (hJ : ∀ e, 0 ≤ J e) {f h f' h' : Fin k → I → ℝ}
    (hs : ∀ l, f' l = f l ∧ h' l = h l ∨ f' l = h l ∧ h' l = f l) :
    times u v hJ i j f' h' = times u v hJ i j f h := bridges_swap _ hs

/-- The bridges may be read in any order. -/
theorem perm (hJ : ∀ e, 0 ≤ J e) (f h : Fin k → I → ℝ) (σ : Equiv.Perm (Fin k))
    {A : (Fin k → I → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, A (fun l => T (σ l)) ∂times u v hJ i j f h =
      ∫⁻ T, A T ∂times u v hJ i j (fun l => f (σ l)) fun l => h (σ l) :=
  bridges_perm _ f h σ hA

/-- Alternating cuts: the even moments of a weighted time of the first bridge. The case
`l = 1` has one double label of each sign. -/
theorem power (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    {f h : Fin (k + 1) → I → ℝ} (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) {a : I → ℝ} (ha : 0 ≤ a) (l : ℕ) :
    ∫⁻ T, ENNReal.ofReal ((∑ x, a x * T 0 x) ^ (2 * l)) *
        ENNReal.ofReal (level u v J i j (1 - total T) G P M) ∂times u v hJ i j f h ≤
      ((2 * l).factorial : ℝ≥0∞) * ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (labels i j (ends f + P) (ends h + M) σ).re *
          ‖∑ x, (a x : ℂ) * coord i j (σ x) ^ 2‖ ^ (2 * l) *
            G fun x => (spinProj i j (σ x)).val) := bridges_power hij hJ hG h₀ hf hh hP hM ha l

/-- The Dirichlet law of the times at a site visited by all bridges, reconnect/pin.md (4):
one unit parameter for every bridge and `N / 2` for the remaining squared radius. -/
theorem law (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (o : I)
    {A : (Fin k → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, {T : Fin k → I → ℝ | ∀ l, 0 < T l o}.indicator (fun T => A fun l => T l o) T
        ∂times u v hJ i j f h =
      ENNReal.ofReal (pinned u v J i j f h o * Real.Gamma (half N + (2 * k : ℕ)) /
        Real.Gamma (half N)) *
        ∫⁻ t in simplex k 1, A t * ENNReal.ofReal ((1 - ∑ l, t l) ^ (half N - 1)) := by
  rw [visit_law hij hJ hf hh o hA, ← lintegral_indicator (measurableSet_simplex k 1)]
  refine congrArg (_ * ·) (lintegral_congr fun t => ?_)
  by_cases ht : t ∈ simplex k 1
  · rw [rest, indicator_of_mem ht, indicator_of_mem ht]
  · rw [rest, indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]

/-- The mixed moments of the times at one site with arbitrary positive real exponents. -/
theorem moment (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (o : I)
    {p : Fin k → ℝ} (hp : ∀ l, 0 < p l) :
    ∫⁻ T, ∏ l, ENNReal.ofReal (T l o) ^ p l ∂times u v hJ i j f h =
      ENNReal.ofReal (pinned u v J i j f h o * (∏ l, Real.Gamma (1 + p l)) *
        Real.Gamma (half N + (2 * k : ℕ)) / Real.Gamma (half N + k + ∑ l, p l)) := by
  have hA : Measurable fun t : Fin k → ℝ => ∏ l, ENNReal.ofReal (t l) ^ p l :=
    Finset.measurable_fun_prod _ fun l _ => (measurable_pi_apply l).ennreal_ofReal.pow_const _
  have hl := visit_law (u := u) (v := v) hij hJ hf hh o hA
  have hr := rest_integral N (a := fun l => 1 + p l) fun l => by linarith [hp l]
  simp only [add_sub_cancel_left] at hr
  rw [hr, ← ENNReal.ofReal_mul (strength_nonneg hij hJ hf hh o)] at hl
  refine Eq.trans (lintegral_congr_ae ?_) (hl.trans (congrArg ENNReal.ofReal ?_))
  · filter_upwards [support (i := i) (j := j) (u := u) (v := v) hJ f h] with T hT
    by_cases hv : ∀ l, 0 < T l o
    · rw [indicator_of_mem (show T ∈ {T : Fin k → I → ℝ | ∀ l, 0 < T l o} from hv)]
    · rw [indicator_of_notMem (show T ∉ {T : Fin k → I → ℝ | ∀ l, 0 < T l o} from hv)]
      obtain ⟨l, hn⟩ := not_forall.mp hv
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [ENNReal.ofReal_of_nonpos (not_lt.mp hn), ENNReal.zero_rpow_of_pos (hp l)]
  · have hs : half N + ∑ l, (1 + p l) = half N + k + ∑ l, p l := by
      rw [Finset.sum_add_distrib]
      simp
      ring
    have hg := (Real.Gamma_pos_of_pos (half_pos N)).ne'
    rw [hs, strength]
    field_simp

/-- The mass on which all bridges visit a site, reconnect/pin.md (3). -/
theorem visit (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (o : I) :
    times u v hJ i j f h {T | ∀ l, 0 < T l o} =
      ENNReal.ofReal (table u v J i j (ends f + ends h)
        (Multiset.replicate (2 * k) (Pi.single o 1)) / (2 * k).factorial *
          Real.Gamma (half N + (2 * k : ℕ)) / Real.Gamma (half N + k)) := by
  have hl := visit_law (u := u) (v := v) hij hJ hf hh o (A := fun _ => 1) measurable_const
  have hr := rest_integral N (a := fun _ : Fin k => 1) fun _ => one_pos
  simp only [sub_self, ENNReal.rpow_zero, Finset.prod_const_one, one_mul, Real.Gamma_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hr
  have hS : MeasurableSet {T : Fin k → I → ℝ | ∀ l, 0 < T l o} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const
      ((measurable_pi_apply o).comp (measurable_pi_apply l))
  simp only [one_mul] at hl
  rw [lintegral_indicator_const hS, one_mul, hr,
    ← ENNReal.ofReal_mul (strength_nonneg hij hJ hf hh o)] at hl
  refine hl.trans (congrArg ENNReal.ofReal ?_)
  have hg := (Real.Gamma_pos_of_pos (half_pos N)).ne'
  rw [strength, pinned]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Result
end
