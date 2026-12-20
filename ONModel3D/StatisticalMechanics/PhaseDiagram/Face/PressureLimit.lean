module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Unique
import Mathlib.Analysis.SpecificLimits.Normed

/-! Selection by the lower pressure bound in continuity/periodic.md,
lines 48–50. The argument uses only the size of each quotient and
eventual injectivity on fixed finite patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation

variable {N : ℕ+} {β : ℝ} {e : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

private theorem coordinate_lower {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T)
    {a L C : ℝ} (ha : 0 < a) (hL : 0 < L) (hv : L^3 ≤ Fintype.card T)
    (hc : 1/a * (Fintype.card T : ℝ) * spontaneousMagnetization N β ≤
      Real.log (fieldFactor β p e (1/a)) + C * L^2) :
    spontaneousMagnetization N β - |C| * (a/L) ≤ magnetization (fieldState β p e (1/a)) e := by
  have hs : C * L^2 ≤ 1/a * (Fintype.card T : ℝ) * (|C| * (a/L)) := by
    calc
      _ ≤ |C| * L^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ = 1/a * L^3 * (|C| * (a/L)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity))
        (by positivity)
  have hf := (Real.log_le_iff_le_exp (fieldFactor_pos β p e (1/a))).mpr
    (fieldFactor_le β p e (1/a))
  apply le_of_mul_le_mul_left _ (mul_pos (one_div_pos.mpr ha) ((pow_pos hL 3).trans_le hv))
  linarith only [hc,hs,hf]

private theorem tendsto_ratio :
    Tendsto (fun k : ℕ => (k+1:ℝ) / (↑(2^(k+2) : ℕ) : ℝ)) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)).div_const 2
  rw [zero_div] at ht
  refine ht.congr fun k => ?_
  simp only [Function.comp_apply,pow_one,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
    div_div,pow_succ (2:ℝ) (k+1)]

theorem IsMaximal.tendsto_fieldState_of_pressure (hm : IsMaximal β e μ)
    (hN : 3 ≤ N.val) (hβ : 0 < β)
    {T : ℕ → Type} [∀ k, AddCommGroup (T k)] [∀ k, Fintype (T k)] {p : ∀ k, Site →+ T k}
    (hp : ∀ S : Finset Site, ∀ᶠ k in atTop, Set.InjOn (p k) (S : Set Site))
    (C : ℝ) (hc : ∀ᶠ k : ℕ in atTop, (1/(k+1:ℝ)) * (Fintype.card (T k) : ℝ) *
      spontaneousMagnetization N β ≤ Real.log (fieldFactor β (p k) e (1/(k+1:ℝ))) +
        C * (↑(2^(k+2) : ℕ) : ℝ)^2)
    (hv : ∀ k, (2^(k+2))^3 ≤ Fintype.card (T k)) :
    Tendsto (fun k : ℕ => fieldState β (p k) e (1/(k+1:ℝ))) atTop (𝓝 μ) := by
  let u := fun k : ℕ => fieldState β (p k) e (1/(k+1:ℝ))
  have hh : Tendsto (fun k : ℕ => 1/(k+1:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (tendsto_ratio.const_mul |C|).const_sub (spontaneousMagnetization N β)
  rw [mul_zero,sub_zero] at hl
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht,hg⟩ := gibbs_of_field_tendsto (hh.mono_left hU)
    (fun S => (hp S).filter_mono hU) hu
  have hf : Continuous (fun ν : ProbabilityMeasure (SpinConfiguration N) => magnetization ν e) :=
    (EuclideanSpace.proj e).continuous.comp (continuous_magnetization N)
  have hlow : spontaneousMagnetization N β ≤ magnetization (U.map u).lim e := by
    refine le_of_tendsto_of_tendsto (hl.mono_left hU) ((hf.tendsto _).comp hu) ?_
    filter_upwards [hc.filter_mono hU] with k hk
    exact coordinate_lower (p k) (by positivity) (by positivity) (by exact_mod_cast hv k) hk
  have hupp : magnetization (U.map u).lim e ≤ spontaneousMagnetization N β :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le _ e).trans (norm_magnetization_le ht hg)))
  rw [hm.unique hN hβ (ν := (U.map u).lim) ⟨ht,hg,le_antisymm hupp hlow⟩]
  exact hu

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
