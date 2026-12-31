module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Limit
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-! At a positive tilt the expected block sum bounds the logarithm of
the exponential moment. The resulting upper tail has volume speed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open MeasureTheory PhaseDiagram Stiffness.Window
open Typical (cube)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {p : Site →+ T}
  {β h t u ε : ℝ} {n : ℕ}

theorem integral_block (hn : 1 ≤ n) (hp : Set.InjOn p (cube n : Set Site))
    (F : C(Spin N, ℝ)) (ρ : ProbabilityMeasure (PeriodicConfig N T)) :
    (∫ η, ∑ i ∈ (cube n).image p, F (η i) ∂ρ.toMeasure) =
      (∫ σ, F (σ 0) ∂(cubeLaw hn (periodLaw p ρ)).toMeasure) * (n:ℝ)^3 := by
  have hc : Continuous fun σ : SpinConfiguration N => F (σ 0) :=
    F.continuous.comp (continuous_apply 0)
  rw [integral_cubeLaw _ _ hc, div_mul_cancel₀ _ (by positivity)]
  simp_rw [Finset.sum_image hp]
  have hi (i : Site) (_ : i ∈ cube n) :
      Integrable (fun η => F (η (p i))) ρ.toMeasure :=
    integrable_torus ρ (F.continuous.comp (continuous_apply (p i)))
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_translate i _ hc, integral_periodLaw _ _
    (F := fun σ => F (StatisticalMechanics.shift i σ 0)) (hc.comp (continuous_shift i))]
  simp only [StatisticalMechanics.shift, add_zero, extendPeriod]

omit [DecidableEq T] in
private theorem variational (β h t : ℝ) (p : Site →+ T) (F : C(Spin N, ℝ)) (B : Finset T) :
    (∫ η, Real.exp (t * ∑ i ∈ B, F (η i)) ∂Ghost.law N β p h) ≤
      Real.exp (t * ∫ η, ∑ i ∈ B, F (η i) ∂(loadLaw β p (energy F B h t)).toMeasure) := by
  let μ := Ghost.law N β p h
  let W := source F B t
  have hi := W.continuous.rexp.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hl := Quenched.logTilt_sub_le_integral_sub μ W.continuous (continuous_const (y := (0:ℝ)))
  simp only [Length.logTilt, Real.exp_zero, integral_const, probReal_univ, one_smul,
    Real.log_one, sub_zero] at hl
  have he : μ.tilted W = (loadLaw β p (energy F B h t)).toMeasure := by
    let A := source (spinCoordinate N 0) (Finset.univ : Finset T) h
    change ((torusLaw N β p).toMeasure.tilted A).tilted W =
      (torusLaw N β p).toMeasure.tilted (⇑A + ⇑W)
    rw [tilted_tilted (integrable_torus _ A.continuous.rexp)]
  rw [he] at hl
  rw [← integral_const_mul]
  exact (Real.log_le_iff_le_exp (integral_exp_pos hi)).mp hl

theorem event (hn : 1 ≤ n) (hp : Set.InjOn p (cube n : Set Site))
    (F : C(Spin N, ℝ)) (ht : 0 < t)
    (hf : (∫ σ, F (σ 0) ∂(state hn β F p h t).toMeasure) ≤ u + ε) :
    (Ghost.law N β p h).real
      {η | (u + 2*ε) * (n:ℝ)^3 ≤ ∑ i ∈ (cube n).image p, F (η i)} ≤
        Real.exp (-(t * ε) * (n:ℝ)^3) := by
  let B := (cube n).image p
  let f (η : PeriodicConfig N T) := ∑ i ∈ B, F (η i)
  have hi : Integrable (fun η => Real.exp (t * f η)) (Ghost.law N β p h) :=
    (source F B t).continuous.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (X := f) ((u + 2*ε) * (n:ℝ)^3) ht.le hi
  have hmg := variational β h t p F ((cube n).image p)
  rw [integral_block hn hp F] at hmg
  change ProbabilityTheory.mgf f (Ghost.law N β p h) t ≤
    Real.exp (t * ((∫ σ, F (σ 0) ∂(state hn β F p h t).toMeasure) * (n:ℝ)^3)) at hmg
  refine hg.trans ((mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (n:ℝ)^3)) ht.le)) (le_of_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
