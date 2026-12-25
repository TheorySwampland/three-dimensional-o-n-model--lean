module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Charge
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Bond
import ONModel3D.StatisticalMechanics.FixedCenter.Pin
import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Periodic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.LowerCharge

/-! All axial values are strictly positive, large-charge/tensorhardy.md, section on
axis sums. Positivity at distance one propagates by logarithmic convexity. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {φ : Spin N → ℝ} {T : Site → ℝ}

theorem IsReading.pos (h : IsReading ν φ T) (h1 : 0 < T (axis 1)) (r : ℕ) : 0 < T (axis r) := by
  have key (n : ℕ) : 0 < T (axis n) ∧ 0 < T (axis (n + 1)) := by
    induction n with
    | zero => exact ⟨h1.trans_le (h.antitone (Nat.zero_le 1)),h1⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hc := h.logConvex (a := n) (b := n + 1 + 1) (s := n + 1) (by ring)
      exact pos_of_mul_pos_right ((pow_pos ih.2 2).trans_le hc) ih.1.le
  exact (key r).1

/-- A spin with two given nonzero components. -/
private theorem exists_spin (h : i ≠ j) : ∃ s : Spin N, s.val i ≠ 0 ∧ s.val j ≠ 0 := by
  let s := FixedCenter.poleSpin i
  have hi : s.val i = 1 := FixedCenter.poleSpin_apply i
  have hj : s.val j = 0 := by simp [s,FixedCenter.poleSpin,Length.pole_apply,h.symm]
  refine ⟨rotateSpin (planeRotation h (Real.pi / 4)) s,?_,?_⟩
  · change planeRotation h (Real.pi / 4) s.val i ≠ 0
    rw [planeRotation_first,hi,hj,Real.cos_pi_div_four]
    simp
  · change planeRotation h (Real.pi / 4) s.val j ≠ 0
    rw [planeRotation_second,hi,hj,Real.sin_pi_div_four]
    simp

private abbrev near : Site := Pi.single 0 1

private theorem square_pos (hg : IsGibbsState β ν) (h : i ≠ j) :
    0 < spinMoment ν ![i,j,i,j,i,j,i,j] ![0,0,near,near,0,0,near,near] := by
  let F : C(SpinConfiguration N,ℝ) :=
    ⟨_,continuous_spinProduct ![i,j,i,j,i,j,i,j] ![0,0,near,near,0,0,near,near]⟩
  have hF (σ) : F σ = ((σ 0).val i * (σ 0).val j * (σ near).val i * (σ near).val j) ^ 2 := by
    change (∏ k : Fin 8, (σ (![0,0,near,near,0,0,near,near] k)).val (![i,j,i,j,i,j,i,j] k)) = _
    rw [Fin.prod_univ_eight]
    change (σ 0).val i * (σ 0).val j * (σ near).val i * (σ near).val j * (σ 0).val i *
      (σ 0).val j * (σ near).val i * (σ near).val j = _
    ring
  let Λ : Finset Site := {0,near}
  have hr (σ : SpinConfiguration N) : 0 < resample β Λ F σ := by
    obtain ⟨s,hi,hj⟩ := exists_spin h
    have := FixedCenter.patternLaw_openPos β Λ fun x => (σ x).val
    rw [resample,← integral_patternLaw]
    have hc : Continuous fun η : Pattern N Λ => F (fillRegion Λ σ η) :=
      F.continuous.comp (by
        refine continuous_pi fun x => ?_
        unfold fillRegion
        split_ifs
        · exact continuous_apply _
        · exact continuous_const)
    refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun η => by dsimp only; rw [hF]; positivity) (x := fun _ => s) ?_
    have h0 : fillRegion Λ σ (fun _ => s) 0 = s := by simp [fillRegion,Λ]
    have h1 : fillRegion Λ σ (fun _ => s) near = s := by simp [fillRegion,Λ]
    rw [hF,h0,h1]
    positivity
  have he : spinMoment ν ![i,j,i,j,i,j,i,j] ![0,0,near,near,0,0,near,near] =
      ∫ σ, resample β Λ F σ ∂ν.toMeasure := by
    change (∫ σ, F σ ∂ν.toMeasure) = _
    simpa only [integral_updateLaw] using integral_update_of_gibbs hg Λ (F := F)
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [he]
  refine (integral_pos_iff_support_of_nonneg (fun σ => (hr σ).le)
    ((continuous_resample β Λ F).integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [Function.support_eq_univ fun σ => (hr σ).ne',measure_univ]
  exact zero_lt_one

private theorem torus_lower {A : Type} [AddCommGroup A] [Fintype A] (hβ : 0 ≤ β) (p : Site →+ A)
    (i j : Fin N) : β ^ 2 / 2 * Real.exp (-β) *
      spinMoment (torusState N β p) ![i,j,i,j,i,j,i,j] ![0,0,near,near,0,0,near,near] ≤
        spinMoment (torusState N β p) ![i,j,i,j] ![0,0,near,near] := by
  have hb := bond_lower hβ p i j (p 0)
  have hy : p 0 + p (Pi.single 0 1) = p near := by rw [← map_add,zero_add]
  rw [hy] at hb
  have h8 (η : A → Spin N) : ∏ k, (extendPeriod p η (![0,0,near,near,0,0,near,near] k)).val
      (![i,j,i,j,i,j,i,j] k) = monomial ![i,j,i,j,i,j,i,j]
        ![p 0,p 0,p near,p near,p 0,p 0,p near,p near] η := by
    rw [monomial,Fin.prod_univ_eight,Fin.prod_univ_eight]
    rfl
  have h4 (η : A → Spin N) : ∏ k, (extendPeriod p η (![0,0,near,near] k)).val (![i,j,i,j] k) =
      monomial ![i,j,i,j] ![p 0,p 0,p near,p near] η := by
    rw [monomial,Fin.prod_univ_four,Fin.prod_univ_four]
    rfl
  rw [spinMoment,spinMoment,torusState,integral_periodLaw p _ (continuous_spinProduct _ _),
    integral_periodLaw p _ (continuous_spinProduct _ _),integral_torusLaw,integral_torusLaw]
  simp only [h8,h4]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (torusPartition_pos N β p).le

theorem double_pos (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    0 < charge i j 2 ν (axis 1) := by
  have hu := (zeroPhase_all N β h.pos h.zero).1
  have ht := hu.tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  rw [← stationary_eq_isotropic_of_zero h.pos h.zero h.stationary h.gibbs] at ht
  have hl := le_of_tendsto_of_tendsto'
    ((((continuous_spinMoment ![i,j,i,j,i,j,i,j] ![0,0,near,near,0,0,near,near]).tendsto ν).comp
      ht).const_mul (β ^ 2 / 2 * Real.exp (-β)))
    (((continuous_spinMoment ![i,j,i,j] ![0,0,near,near]).tendsto ν).comp ht)
    fun k => torus_lower h.pos.le (dyadicProjection k) i j
  have hβ := h.pos
  have hp := (mul_pos (by positivity) (square_pos h.gibbs hij)).trans_le hl
  rw [charge_two (Threshold.signed_input h.pos h.zero h.stationary h.gibbs).2.1 hij]
  refine mul_pos (by norm_num) (hp.trans_eq ?_)
  rw [spinMoment]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [Fin.prod_univ_four]
  change (σ 0).val i * (σ 0).val j * (σ near).val i * (σ near).val j = _
  rw [show axis 1 = near by simp [axis]]
  ring

theorem single_pos (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    0 < charge i j 1 ν (axis 1) := by
  have hr := reading_one h i j
  by_contra hn
  have h0 := le_antisymm (not_lt.mp hn) (hr.nonneg _)
  refine h.divergent (summable_of_ne_finset_zero (s := {0}) fun x hx => ?_)
  have hx' : x ≠ 0 := by simpa using hx
  have hb : ((1 : ℕ) : ℝ) ≤ ‖x‖ := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx'
    refine le_trans ?_ (norm_le_pi_norm x k)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hk
  have ht := le_antisymm ((hr.le_axis hb).trans_eq h0) (hr.nonneg x)
  have hs := (Threshold.signed_input h.pos h.zero h.stationary h.gibbs).2.1
  rw [charge_one hs h.stationary] at ht
  have hN : (2 : ℝ) / N ≠ 0 := by positivity
  exact (mul_eq_zero.mp ht).resolve_left hN

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
