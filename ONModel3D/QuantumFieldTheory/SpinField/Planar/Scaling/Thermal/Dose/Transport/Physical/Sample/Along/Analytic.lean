module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Tracker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.Constructions

/-! The limiting real line of observations has derivatives given by
every normalized difference. Any sequence tracking the specified
displacement has the same limiting value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

open Filter Set
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι} {a : ι → ℝ} {B : ℕ → ℝ}
    {f : ℕ → ι → ℤ → ℝ}

namespace Difference

open Asymptotics
open Thermal.Exclusion.Wall.Separation.Patch.Analytic (analytic_of_factorial)

private theorem compact {g : ι → ℝ} {c : ℝ} (hb : ∀ᶠ i in (U : Filter ι), |g i| ≤ c) :
    ∃ x, |x| ≤ c ∧ Tendsto g (U : Filter ι) (𝓝 x) := by
  have hm : Icc (-c) c ∈ U.map g :=
    Ultrafilter.mem_map.mpr (hb.mono fun _ hi => abs_le.mp hi)
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x,abs_le.mpr hx,ht⟩

private theorem deriv_of_remainder {g : ℝ → ℝ} {t v c : ℝ}
    (h : ∀ y, |g y - g t - (y-t)*v| ≤ |y-t|^2*c) : HasDerivAt g v t := by
  have hl := (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide)).const_mul_left c
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr (IsLittleO.of_bound fun ε hε => ?_)
  filter_upwards [hl.def hε] with u hu
  have he := h (t+u)
  rw [add_sub_cancel_left,sq_abs,mul_comm _ c] at he
  rw [smul_eq_mul,Real.norm_eq_abs]
  exact he.trans ((le_abs_self _).trans hu)

theorem smooth (h : Difference U a f B) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n t, HasDerivAt (g n) (g (n+1) t) t) ∧
      (∀ n t, |g n t| ≤ B n) ∧
      ∀ n (r : ι → ℤ) t, Tendsto (fun i => a i * r i) (U : Filter ι) (𝓝 t) →
        Tendsto (fun i => f n i (r i)) (U : Filter ι) (𝓝 (g n t)) := by
  choose k hk using h.rounding
  choose g hg hl using fun (n : ℕ) (t : ℝ) => compact (U := U)
    (g := fun i => f n i (k t i)) ((h.bound n).mono fun i hi => hi _)
  refine ⟨g,?_,hg,?_⟩
  · intro n t
    refine deriv_of_remainder (c := B (n+2)) fun y => ?_
    refine le_of_tendsto_of_tendsto
      (((hl n y).sub (hl n t)).sub (((hk y).sub (hk t)).mul (hl (n+1) t))).abs
      ((((hk y).sub (hk t)).abs.pow 2).mul_const (B (n+2))) ?_
    exact (h.second n).mono fun i hi => hi (k t i) (k y i)
  intro n r t hr
  have he := (hr.sub (hk t)).abs.mul_const (B (n+1))
  rw [sub_self,abs_zero,zero_mul] at he
  have h₀ : Tendsto (fun i => f n i (r i) - f n i (k t i)) (U : Filter ι) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he)
    filter_upwards [h.first n] with i hi
    rw [Real.norm_eq_abs]
    exact hi _ _
  simpa only [sub_add_cancel,zero_add] using h₀.add (hl n t)

private theorem iterated {g : ℕ → ℝ → ℝ}
    (hd : ∀ n t, HasDerivAt (g n) (g (n+1) t) t) (n : ℕ) :
    iteratedDeriv n (g 0) = g n := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun t => (hd n t).deriv

theorem analytic {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (h : Difference U a f (fun n => b*c^n*n.factorial)) :
    ∃ g : ℝ → ℝ, (∀ t, AnalyticAt ℝ g t) ∧
      (∀ n t, |iteratedDeriv n g t| ≤ b*c^n*n.factorial) ∧
      ∀ (r : ι → ℤ) t, Tendsto (fun i => a i * r i) (U : Filter ι) (𝓝 t) →
        Tendsto (fun i => f 0 i (r i)) (U : Filter ι) (𝓝 (g t)) := by
  obtain ⟨g,hd,hg,hl⟩ := h.smooth
  refine ⟨g 0,?_,fun n t => by rw [iterated hd]; exact hg n t,hl 0⟩
  intro t
  let G (n : ℕ) (u : ℝ) := g n (u+t)
  have hD (n : ℕ) (u : ℝ) : HasDerivAt (G n) (G (n+1) u) u := by
    simpa only [Function.comp_def,id_eq,mul_one] using
      (hd n (u+t)).comp u ((hasDerivAt_id u).add_const t)
  have hh : AnalyticAt ℝ (G 0) 0 := by
    refine analytic_of_factorial hc hb zero_lt_one ?_ ?_
    · intro n u _
      rw [iterated hD]
      exact (hD n u).differentiableAt
    intro n u _
    rw [iterated hD,Real.norm_eq_abs]
    exact hg n _
  have ha : AnalyticAt ℝ (fun u : ℝ => u-t) t :=
    analyticAt_id.sub analyticAt_const
  have hh' : AnalyticAt ℝ (G 0) (t-t) := by rwa [sub_self]
  simpa only [Function.comp_def,G,sub_add_cancel] using
    hh'.comp (f := fun u : ℝ => u-t) ha

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
