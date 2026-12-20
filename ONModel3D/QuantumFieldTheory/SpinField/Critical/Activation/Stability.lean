module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The zero-magnetization specialization of os/vector/activate.md
(7) and continuity/resample.md (3). For every tolerance first choose
δ, then take a sufficiently large even torus with h = 1 / m. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge (Disc Residual spinProj)
open Filter

variable {N : ℕ+} {i j : Fin N}

variable {β : ℝ} {k : ℕ}

theorem errorTerm_upper (β : ℝ) (e : Fin N) {m : ℕ} (hm : 0 < m) :
    errorTerm β (quotient (m^2)) e (1/m) (2*m^2) ≤
      ((248 * |β| + 1) * 700 * (1/(m:ℝ)) +
        216 * ‖magnetization (fieldState β (quotient (m^2)) e (1/m))‖) *
        (1/(m:ℝ)) * (box (m^2)).card := by
  let n := m^2
  let V : ℝ := (box n).card
  let h := 1/(m:ℝ)
  let M := magnetization (fieldState β (quotient n) e h)
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ 1 := by
    exact div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ m from hm))
  have hn : 1 ≤ n := pow_pos hm 2
  have hw : 700 * (n:ℝ)^2 ≤ 700 * (h^2 * V) :=
    mul_le_mul_of_nonneg_left (window_volume_lower hm) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left ((surface_le hn).trans hw)
    (by positivity : (0 : ℝ) ≤ 248 * |β|)
  have hc : h * ((Fintype.card (Cell n) : ℝ) - (box (2*n+1)).card) ≤
      700 * (h^2 * V) :=
    (mul_le_mul_of_nonneg_left ((complement_le hn).trans hw) hh.le).trans
      (mul_le_of_le_one_left (by unfold V; positivity) hle)
  have hM : M e ≤ ‖M‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le M e))
  have hu := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hM
    (Nat.cast_nonneg (Fintype.card (Cell n)))).trans (mul_le_mul_of_nonneg_right
      (volume_le n) (norm_nonneg _))) hh.le
  refine (add_le_add (add_le_add hs hc) hu).trans_eq ?_
  dsimp only [V,M,h,n]
  ring

theorem eventual_errorTerm (e : Fin N) (hm : spontaneousMagnetization N β = 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, errorTerm β (quotient (m^2)) e (1/m) (2*m^2) ≤
      δ^2 * (1/(m:ℝ)) * (box (m^2)).card := by
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hh : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hv := field_magnetization_tendsto_zero (T := fun m => Cell (m^2))
    (p := fun m => quotient (m^2)) e hm hh (fun S => hs.eventually (quotient_eventual S))
  have ht := (hh.const_mul ((248 * |β| + 1) * 700)).add (hv.norm.const_mul 216)
  rw [norm_zero,mul_zero,mul_zero,zero_add] at ht
  filter_upwards [ht.eventually_le_const (sq_pos_of_pos hd),eventually_gt_atTop 0] with m h hm
  exact (errorTerm_upper β e hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))

theorem HasPressure.stable {e : Residual i j} (hp : HasPressure β e k)
    (hm : spontaneousMagnetization N β = 0) (p : Fin k → Slot i j) (b : Fin k → Bool) :
    Stable β (window p b) := by
  intro ε hε
  obtain ⟨c,C,hc,hC,hb⟩ := hp
  let K := 2^k * (1+C+((3/2 : ℝ)^k)^2)
  have hK : 0 < K := by unfold K; positivity
  let δ := min c (ε/K)
  have hd : 0 < δ := lt_min hc (div_pos hε hK)
  have he : K * δ ≤ ε := (le_div_iff₀' hK).mp (min_le_right _ _)
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨m,hm',ha,hr⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hs.eventually (windows_eventual p)).and (eventual_errorTerm e.val hm hd))).exists
  let n := m^2
  let h := 1/(m:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have ht : h ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ m from hm'))
  have hA : (box n).Nonempty := by
    rw [← Finset.card_pos,Pressure.box_card]
    positivity
  refine ⟨box (2*n+1),box n,readings (fieldState β (quotient n) e.val h) (window p b),hA,?_⟩
  intro μ hμ hg
  refine (uniform_mean e.val _ (quotient_neighborhood n) _ p b ha hh ht hd hm hμ hg hr
    (fun d => hb (quotient n) (box n) p d (quotient_windows n) h δ hh ht hd
      (min_le_left _ _))).trans ?_
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem exists_residual (hN : 3 ≤ N.val) (i j : Fin N) : Nonempty (Residual i j) := by
  have hc : ({i,j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card :=
    lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ,Fintype.card_fin]; exact hN)
  obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨e,by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using he⟩

theorem map_pr_eq_of_pressure {e : Residual i j} (hp : ∀ k, HasPressure β e k)
    (hm : spontaneousMagnetization N β = 0)
    {μ ν μ' ν' : ProbabilityMeasure (SpinConfiguration N)} {C D : ℝ≥0}
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν)
    (hμ : IsGibbsState β μ') (hν : IsGibbsState β ν')
    (hc : μ'.toMeasure ≤ C • μ.toMeasure) (hd : ν'.toMeasure ≤ D • ν.toMeasure) :
    μ'.toMeasure.map (pr i j) = ν'.toMeasure.map (pr i j) :=
  map_pr_eq_of_stable (fun k => (hp k).stable hm) ht hg ht' hg' hμ hν hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
