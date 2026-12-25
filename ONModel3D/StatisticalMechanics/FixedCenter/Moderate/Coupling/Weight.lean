module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Mix
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.NormNum

/-! The weight of the shares at fixed spins. It is log-supermodular, symmetric in the
two planes, and changes by a bounded factor when the share of one site is moved. The
tilts of the two planes are monotone in opposite directions,
critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane (charge localRatio)
open Exchange (edgeTable tableRatio)
open scoped InnerProductSpace unitInterval

variable {N : ℕ+} {a b c d : Fin N} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ}

/-- The complementary shares. -/
def complement (s : V → I) (i : V) : I := unitInterval.symm (s i)

omit [Fintype V] in
theorem complement_complement (s : V → I) : complement (complement s) = s :=
  funext fun i => unitInterval.symm_symm (s i)

omit [Fintype V] in
theorem continuous_complement : Continuous (complement (V := V)) :=
  continuous_pi fun i => unitInterval.continuous_symm.comp (continuous_apply i)

theorem integral_complement {f : (V → I) → ℝ} (hf : Continuous f) :
    ∫ s, f (complement s) = ∫ s, f s := by
  have hp : MeasurePreserving (complement (V := V)) volume volume :=
    measurePreserving_pi _ _ (f := fun _ => unitInterval.symm)
      fun _ => unitInterval.measurePreserving_symm
  conv_rhs => rw [← hp.map_eq]
  exact (integral_map hp.aemeasurable hf.aestronglyMeasurable).symm

section Order

variable (η : V → Spin N)

omit [Fintype V] in
theorem first_mono {s r : V → I} (h : s ≤ r) : first a b c d η s ≤ first a b c d η r :=
  fun i => mul_le_mul_of_nonneg_left (h i) (both_nonneg _)

omit [Fintype V] in
theorem complement_anti {s r : V → I} (h : s ≤ r) : complement r ≤ complement s :=
  fun i => unitInterval.symm_le_symm.mpr (h i)

omit [Fintype V] in
theorem first_inf (s r : V → I) :
    first a b c d η (s ⊓ r) = first a b c d η s ⊓ first a b c d η r := by
  funext i
  have hm : Monotone fun x : I => both a b c d (η i) * x.val :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (both_nonneg _)
  exact hm.map_inf (s i) (r i)

omit [Fintype V] in
theorem first_sup (s r : V → I) :
    first a b c d η (s ⊔ r) = first a b c d η s ⊔ first a b c d η r := by
  funext i
  have hm : Monotone fun x : I => both a b c d (η i) * x.val :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (both_nonneg _)
  exact hm.map_sup (s i) (r i)

omit [Fintype V] in
theorem complement_inf (s r : V → I) : complement (s ⊓ r) = complement s ⊔ complement r := by
  have h : Antitone unitInterval.symm := fun _ _ h => unitInterval.symm_le_symm.mpr h
  exact funext fun i => h.map_inf (s i) (r i)

omit [Fintype V] in
theorem complement_sup (s r : V → I) : complement (s ⊔ r) = complement s ⊓ complement r := by
  have h : Antitone unitInterval.symm := fun _ _ h => unitInterval.symm_le_symm.mpr h
  exact funext fun i => h.map_sup (s i) (r i)

theorem tableSum_pos (x : V → ℝ) : 0 < tableSum u v J x := XY.partition_pos _ _ _

theorem tableSum_lattice (hJ : ∀ e, 0 ≤ J e) (x y : V → ℝ) :
    tableSum u v J x * tableSum u v J y ≤ tableSum u v J (x ⊓ y) * tableSum u v J (x ⊔ y) := by
  have h := Exchange.tableLog_supermodular (u := u) (v := v) hJ x y
  have hp := tableSum_pos (u := u) (v := v) (J := J)
  change Real.log (tableSum u v J x) + Real.log (tableSum u v J y) ≤
    Real.log (tableSum u v J (x ⊔ y)) + Real.log (tableSum u v J (x ⊓ y)) at h
  rw [← Real.log_mul (hp _).ne' (hp _).ne', ← Real.log_mul (hp _).ne' (hp _).ne'] at h
  rw [mul_comm (tableSum u v J (x ⊓ y))]
  exact (Real.log_le_log_iff (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))).mp h

theorem shareWeight_pos (s : V → I) : 0 < shareWeight u v J a b c d η s :=
  mul_pos (Real.exp_pos _) (mul_pos (tableSum_pos _) (tableSum_pos _))

theorem shareWeight_eq (s : V → I) : shareWeight u v J a b c d η s =
    Real.exp (∑ e, J e * outer a b c d (η (u e)) (η (v e))) *
      (tableSum u v J (first a b c d η s) * tableSum u v J (first a b c d η (complement s))) := rfl

theorem shareWeight_complement (s : V → I) :
    shareWeight u v J a b c d η (complement s) = shareWeight u v J a b c d η s := by
  rw [shareWeight_eq, shareWeight_eq, complement_complement, mul_comm (tableSum _ _ _ _)]

theorem shareWeight_lattice (hJ : ∀ e, 0 ≤ J e) (s r : V → I) :
    shareWeight u v J a b c d η s * shareWeight u v J a b c d η r ≤
      shareWeight u v J a b c d η (s ⊓ r) * shareWeight u v J a b c d η (s ⊔ r) := by
  have h1 := tableSum_lattice (u := u) (v := v) hJ (first a b c d η s) (first a b c d η r)
  have h2 := tableSum_lattice (u := u) (v := v) hJ (first a b c d η (complement s))
    (first a b c d η (complement r))
  rw [← first_inf, ← first_sup] at h1
  rw [← first_inf, ← first_sup, ← complement_inf, ← complement_sup] at h2
  have hp := tableSum_pos (u := u) (v := v) (J := J)
  have h3 := mul_le_mul h1 h2 (mul_pos (hp _) (hp _)).le (mul_pos (hp _) (hp _)).le
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos
    (Real.exp_pos (∑ e, J e * outer a b c d (η (u e)) (η (v e))))
    (Real.exp_pos (∑ e, J e * outer a b c d (η (u e)) (η (v e))))).le
  simp only [shareWeight_eq]
  linarith

end Order

omit [Fintype V] in
theorem exchange_update [DecidableEq V] {D : ℝ} (hJ : ∀ e, 0 ≤ J e)
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) (ζ τ : V → Spin N) (i : V)
    (h : ∀ k, k ≠ i → ζ k = τ k) : exchange u v J ζ ≤ 2 * |D| + exchange u v J τ := by
  have hi (s t : Spin N) : |⟪s.val,t.val⟫_ℝ| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm s.val t.val
  have he (e : E) : J e * ⟪(ζ (u e)).val,(ζ (v e)).val⟫_ℝ ≤
      2 * (if u e = i ∨ v e = i then J e else 0) + J e * ⟪(τ (u e)).val,(τ (v e)).val⟫_ℝ := by
    split_ifs with hc
    · have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hi (ζ (u e)) (ζ (v e)))).2 (hJ e)
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hi (τ (u e)) (τ (v e)))).1 (hJ e)
      linarith
    · rw [not_or] at hc
      rw [h _ hc.1, h _ hc.2, mul_zero, zero_add]
  refine (Finset.sum_le_sum fun e _ => he e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((hD i).trans (le_abs_self D)) two_pos.le) _

omit [Fintype V] in
theorem continuous_exp_mix (h : Distinct a b c d) :
    Continuous fun p => Real.exp (exchange u v J (mix h p)) :=
  ((LayerBridge.Capacity.continuous_exchange u v J N).comp (continuous_mix h)).rexp

theorem shareWeight_flat [DecidableEq V] {D : ℝ} (h : Distinct a b c d) (hJ : ∀ e, 0 ≤ J e)
    (hD : ∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) (η : V → Spin N) (s : V → I)
    (i : V) (r : I) : shareWeight u v J a b c d η (Function.update s i r) ≤
      Real.exp (2 * |D|) * shareWeight u v J a b c d η s := by
  have hi (s : V → I) : Integrable (fun z => Real.exp (exchange u v J (mix h (η,s,z))))
      ((XY.product V).prod (XY.product V)) :=
    ((continuous_exp_mix h).comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_exchange_mix u v J h, ← integral_exchange_mix u v J h, ← integral_const_mul]
  refine integral_mono (hi _) ((hi _).const_mul _) fun z => ?_
  dsimp only
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr (exchange_update hJ hD _ _ i fun k hk => ?_)
  simp only [mix, Function.update_of_ne hk]

theorem continuous_shareWeight (h : Distinct a b c d) :
    Continuous fun p : (V → Spin N) × (V → I) => shareWeight u v J a b c d p.1 p.2 := by
  simp only [← integral_exchange_mix u v J h]
  have hc : Continuous (Function.uncurry fun (p : (V → Spin N) × (V → I))
      (z : (V → Circle) × (V → Circle)) => Real.exp (exchange u v J (mix h (p.1,p.2,z)))) :=
    (continuous_exp_mix h).comp (by fun_prop)
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := (XY.product V).prod (XY.product V)) hc isCompact_univ

section Tilt

variable (t : E → ℝ)

theorem localRatio_first (h : Distinct a b c d) (p : (V → Spin N) × (V → I) × (V → Circle) ×
    (V → Circle)) : localRatio a b u v J 0 t (mix h p) =
      tableRatio u v J t (first a b c d p.1 p.2.1) := by
  rw [Exchange.localRatio_eq h.ab]
  exact congrArg _ (funext fun i => planar_share_first h _ _)

theorem localRatio_second (h : Distinct a b c d) (p : (V → Spin N) × (V → I) × (V → Circle) ×
    (V → Circle)) : localRatio c d u v J 0 t (mix h p) =
      tableRatio u v J t (first a b c d p.1 (complement p.2.1)) := by
  rw [Exchange.localRatio_eq h.cd]
  exact congrArg _ (funext fun i => planar_share_second h _ _)

theorem continuous_ratio (h : Distinct a b c d) :
    Continuous fun p : (V → Spin N) × (V → I) => tableRatio u v J t (first a b c d p.1 p.2) := by
  have hc := (Large.Plane.continuous_localRatio (N := N) (a := a) (b := b) (u := u) (v := v)
    (J := J) (h := 0) t).comp ((continuous_mix h).comp (show Continuous fun p :
      (V → Spin N) × (V → I) => ((p.1,p.2,1,1) : (V → Spin N) × (V → I) × (V → Circle) ×
        (V → Circle)) by fun_prop))
  refine hc.congr fun p => ?_
  exact localRatio_first t h _

end Tilt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
