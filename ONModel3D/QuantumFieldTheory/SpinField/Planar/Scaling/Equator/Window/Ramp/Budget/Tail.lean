module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
import all ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive information density on any event. A reference
density with total mass one has a universal positive log moment after
division by the true density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian
open LayerBridge.Exterior (read continuous_read)

open scoped Real

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U V J P : Finset Site} {B : ℝ}

def restrict (h : U ⊆ V) (x : Pattern 2 V) : Pattern 2 U :=
  fun i => x ⟨i, h i.property⟩

theorem continuous_restrict (h : U ⊆ V) : Continuous (restrict h) :=
  continuous_pi fun i => continuous_apply (⟨i.val, h i.property⟩ : ↥V)

namespace Density

def ofLaw (hν : IsFreeBoundaryState betaChi ν) (U : Finset Site) : Density U where
  f := windowDensity 2 U (betaChi, ν)
  pos := windowDensity_pos _ _
  mass := integral_windowDensity_one (resamplesWindow_of_gibbs (free_isGibbs hν) U)

def pair (p : Density U) (q : Density V) (h : Disjoint U V) : Density (U ∪ V) where
  f := ⟨fun x => p.f (restrict subset_union_left x) * q.f (restrict subset_union_right x),
    (p.f.continuous.comp (continuous_restrict subset_union_left)).mul
      (q.f.continuous.comp (continuous_restrict subset_union_right))⟩
  pos := fun _ => mul_pos (p.pos _) (q.pos _)
  mass := by
    have hc : Continuous fun x : Pattern 2 (U ∪ V) =>
        p.f (restrict subset_union_left x) * q.f (restrict subset_union_right x) :=
      (p.f.continuous.comp (continuous_restrict subset_union_left)).mul
        (q.f.continuous.comp (continuous_restrict subset_union_right))
    have hl (u : Pattern 2 U) (v : Pattern 2 V) :
        restrict subset_union_left (joinPattern h u v) = u := by
      funext x
      exact join_left h u v x.property _
    have hr (u : Pattern 2 U) (v : Pattern 2 V) :
        restrict subset_union_right (joinPattern h u v) = v := by
      funext x
      exact join_right h u v x.property _
    change (∫ x : Pattern 2 (U ∪ V), p.f (restrict subset_union_left x) *
      q.f (restrict subset_union_right x) ∂reference 2 (U ∪ V)) = 1
    rw [split_integral h (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [hl, hr, integral_const_mul, q.mass, mul_one, p.mass]

variable (p : Density U)

def surcharge (ν : ProbabilityMeasure (SpinConfiguration 2)) (σ : SpinConfiguration 2) :=
  max (Real.log (p.ratio ν σ)) 0

theorem continuous_surcharge (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (p.surcharge ν) :=
  ((p.continuous_ratio ν).log fun σ => (p.ratio_pos ν σ).ne').max continuous_const

theorem square (hν : IsFreeBoundaryState betaChi ν) :
    (∫ σ, p.surcharge ν σ ^ 2 ∂ν.toMeasure) ≤ 4 := by
  have hs := (p.continuous_surcharge ν).pow 2
  have hi := (p.continuous_ratio ν).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, 4 * p.ratio ν σ ∂ν.toMeasure := by
      apply integral_mono (hs.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hi.const_mul 4)
      intro σ
      have hp := p.ratio_pos ν σ
      have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
      rw [Real.log_sqrt hp.le] at he
      have hu : p.surcharge ν σ ≤ 2 * √(p.ratio ν σ) :=
        max_le (by linarith) (by positivity)
      exact (pow_le_pow_left₀ (le_max_right _ _) hu 2).trans_eq (by
        rw [mul_pow, Real.sq_sqrt hp.le]; ring)
    _ = _ := by rw [integral_const_mul, p.integral_ratio hν, mul_one]

theorem event (hν : IsFreeBoundaryState betaChi ν) (E : Set (SpinConfiguration 2)) :
    (∫ σ in E, p.surcharge ν σ ∂ν.toMeasure) ≤ 2 * √(ν.toMeasure.real E) := by
  have hm : MemLp (p.surcharge ν) 2 ν.toMeasure :=
    (p.continuous_surcharge ν).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : MemLp (fun _ : SpinConfiguration 2 => (1 : ℝ)) 2 (ν.toMeasure.restrict E) :=
    memLp_const _
  have h := Stiffness.Compact.integral_mul_le h₁ (hm.restrict E)
  have he : ∀ σ, |p.surcharge ν σ| = p.surcharge ν σ :=
    fun _ => abs_of_nonneg (le_max_right _ _)
  simp only [one_mul, he, one_pow, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ] at h
  have hk := (setIntegral_le_integral (s := E) hm.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)).trans (p.square hν)
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hk]⟩) (by positivity))

end Density

/-- Positive part of the conditional information density is the
quantity used in the plan estimate. -/
def increment (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P U : Finset Site)
    (σ : SpinConfiguration 2) := info ν (J ∪ P) U σ - info ν J U σ

theorem integral_increment (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P U : Finset Site) :
    (∫ σ, increment ν J P U σ ∂ν.toMeasure) = Layer.cmi ν J P U := by
  unfold increment
  rw [integral_sub (info_int ν _ _) (info_int ν _ _), integral_info, integral_info]
  simp only [Layer.cmi, empty_union]
  ring

theorem Split.event (h : Split ν (J ∪ P) U B) (hν : IsFreeBoundaryState betaChi ν)
    (hB : 0 ≤ B) (hd : Disjoint J U) (E : Set (SpinConfiguration 2)) :
    (∫ σ in E, max (increment ν J P U σ) 0 ∂ν.toMeasure) ≤
      (B + 6) * √(ν.toMeasure.real E) := by
  let f := Density.pair (Density.ofLaw hν J) (Density.ofLaw hν U) hd
  have hf (σ : SpinConfiguration 2) : -info ν J U σ = Real.log (f.ratio ν σ) := by
    change _ = Real.log (actual ν J σ * actual ν U σ / actual ν (J ∪ U) σ)
    have hj := positive ν J σ
    have hu := positive ν U σ
    rw [Real.log_div (mul_pos hj hu).ne' (positive _ _ _).ne', Real.log_mul hj.ne' hu.ne']
    unfold info
    ring
  let μ := ν.toMeasure.restrict E
  have hi : Integrable (fun σ => max (increment ν J P U σ) 0) μ :=
    (((info_int ν (J ∪ P) U).sub (info_int ν J U)).sup (integrable_const 0)).restrict
  have H {V : Finset Site} (p : Density V) : Integrable (p.surcharge ν) μ :=
    (p.continuous_surcharge ν).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun σ => B + h.first.surcharge ν σ) μ :=
    (integrable_const _).add (H _)
  have h₂ : Integrable (fun σ => B + h.first.surcharge ν σ + h.second.surcharge ν σ) μ :=
    h₁.add (H _)
  have hg : (∫ σ, max (increment ν J P U σ) 0 ∂μ) ≤
      ∫ σ, B + h.first.surcharge ν σ + h.second.surcharge ν σ + f.surcharge ν σ ∂μ := by
    refine integral_mono hi (h₂.add (H _)) fun σ => ?_
    simp only [increment, sub_eq_add_neg, hf]
    exact max_le (add_le_add ((h.compare σ).trans
      (add_le_add (add_le_add le_rfl (le_max_left _ _)) (le_max_left _ _))) (le_max_left _ _))
      (add_nonneg (add_nonneg (add_nonneg hB (le_max_right _ _)) (le_max_right _ _))
        (le_max_right _ _))
  rw [integral_add h₂ (H _), integral_add h₁ (H _),
    integral_add (integrable_const _) (H _), integral_const, smul_eq_mul] at hg
  have hw : ν.toMeasure.real E ≤ √(ν.toMeasure.real E) := by
    have h₀ : 0 ≤ ν.toMeasure.real E := by positivity
    have h₃ : ν.toMeasure.real E ≤ 1 := measureReal_le_one
    exact (Real.le_sqrt h₀ h₀).mpr (by nlinarith)
  have hv := mul_le_mul_of_nonneg_right hw hB
  unfold μ at hg
  rw [measureReal_restrict_apply_univ] at hg
  exact hg.trans (by linarith only [hv, h.first.event hν E, h.second.event hν E, f.event hν E])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
