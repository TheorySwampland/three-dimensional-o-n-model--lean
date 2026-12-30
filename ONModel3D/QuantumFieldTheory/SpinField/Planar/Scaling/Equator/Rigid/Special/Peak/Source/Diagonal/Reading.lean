module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Round
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A separated response is a point value and a subtracted integral.
Both coefficients below already include the separation cutoff.
They are obtained from the original lattice variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos
open Insertion (Chart plateau regularPart offSites distribution_limit kernel_sequence)

abbrev Kernel := Point 2 → Point 2 → ℝ

def price (C : ℝ) (z q : Point 2) :=
  density 3 z * C * density 3 q * (Cap.singular (chord 0 q) + Cap.singular (chord z q))

structure Representation (F : PairField) (d T ε C : ℝ) (K : Kernel) (m : Point 2 → ℝ) : Prop where
  positive : 0 < ε
  cost : 0 ≤ C
  measured : Measurable (Function.uncurry K)
  measured_mass : Measurable m
  mass : ∀ z, |m z| ≤ density 3 z * C
  body : ∀ z, ∀ᵐ q ∂volume, |K z q| ≤ price C z q
  separated : ∀ z, chord 0 z ≤ ε → K z = 0
  response : ∀ z b, SmoothTest b → b 0 = 0 →
    Cap.outside ε z * Cap.slope F d T z b = b z * m z + ∫ q, regularPart ε b z (K z) q

variable {ι : Type*} {l : Filter ι} [l.NeBot] {K : Kernel} {m : Point 2 → ℝ}
    {F : PairField} {d T ε C : ℝ} {z : Point 2}

theorem price_nonneg (hC : 0 ≤ C) (z q : Point 2) : 0 ≤ price C z q :=
  mul_nonneg (mul_nonneg (mul_nonneg (density_pos _ _).le hC) (density_pos _ _).le)
    (add_nonneg (Cap.singular_nonneg _ _) (Cap.singular_nonneg _ _))

theorem price_continuous {q : Point 2} (C : ℝ) (hq : q ≠ z) :
    ContinuousAt (fun w => price C w q) z := by
  have hu : ContinuousAt (fun y => Cap.singular (chord y q)) z := by
    simp only [Cap.singular, Cap.chord_comm _ q]
    exact (Cap.smooth_chord q).continuous.continuousAt.rpow_const (.inl (Cap.chord_positive hq).ne')
  exact (((smooth_weight 3).continuous.continuousAt.mul continuousAt_const).mul continuousAt_const).mul
    (continuousAt_const.add hu)

theorem kernel_price {A : ι → Chart} {k : Point 2 → ℝ}
    (hr : ∀ᶠ i in l, (A i).Regular ∧ (A i).Estimate ε C)
    (hp : Tendsto (fun i => (A i).center) l (𝓝 z))
    (hk : TendstoLocallyUniformlyOn (fun i => (A i).kernel) k l (offSites z)) :
    ∀ᵐ q ∂volume, |k q| ≤ price C z q := by
  obtain ⟨j, hj, hl, he⟩ := kernel_sequence hr hp hk
  filter_upwards [volume.ae_ne 0, volume.ae_ne z, ae_all_iff.mpr
    (fun n => (hj n).2.body)] with q hq hq' ha
  exact le_of_tendsto_of_tendsto (he q ⟨hq, hq'⟩).abs
    ((price_continuous C hq').tendsto.comp hl) (.of_forall ha)

theorem Representation.of_chart
    (hε : 0 < ε) (hC : 0 ≤ C) (hK : Measurable (Function.uncurry K)) (hm : Measurable m)
    (h : ∀ z, ε < chord 0 z → ∃ A : ι → Chart,
      (∀ᶠ i in l, (A i).Regular ∧ (A i).Estimate ε C) ∧
      Tendsto (fun i => (A i).center) l (𝓝 z) ∧
      TendstoLocallyUniformlyOn (fun i => (A i).kernel) (K z) l (offSites z) ∧
      Tendsto (fun i => (A i).value (plateau ε)) l (𝓝 (m z)) ∧
      ∀ b, SmoothTest b → b 0 = 0 → Tendsto (fun i => (A i).value b) l (𝓝 (Cap.slope F d T z b))) :
    Representation F d T ε C (fun z q => Cap.outside ε z * K z q) (fun z => Cap.outside ε z * m z) := by
  refine ⟨hε, hC, ((Cap.outside_measurable ε).comp measurable_fst).mul hK,
    (Cap.outside_measurable ε).mul hm, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases lt_or_ge ε (chord 0 z) with hz | hz
    · obtain ⟨A, hr, hp, _, hl, _⟩ := h z hz
      rw [abs_mul, abs_of_nonneg (Cap.outside_mem _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Cap.outside_mem ε z).2).trans
        (le_of_tendsto_of_tendsto hl.abs ((((smooth_weight 3).continuous.tendsto z).comp hp).mul_const C)
          (hr.mono fun _ hr' => hr'.2.mass))
    rw [Cap.outside_zero hε hz, zero_mul, abs_zero]
    exact mul_nonneg (density_pos _ _).le hC
  · intro z
    rcases lt_or_ge ε (chord 0 z) with hz | hz
    · obtain ⟨A, hr, hp, hk, _⟩ := h z hz
      filter_upwards [kernel_price hr hp hk] with q hq
      rw [abs_mul, abs_of_nonneg (Cap.outside_mem _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Cap.outside_mem ε z).2).trans hq
    simp only [Cap.outside_zero hε hz, zero_mul, abs_zero]
    exact .of_forall (price_nonneg hC _)
  · intro z hz
    simp [Cap.outside_zero hε hz, funext_iff]
  · intro z b hb h₀
    rcases lt_or_ge ε (chord 0 z) with hz | hz
    · obtain ⟨A, hr, hp, hk, hl, hv⟩ := h z hz
      have he := (distribution_limit hε hC hz hr hp hk (hb.1.of_le (by simp)) hb.2 h₀
        (hv b hb h₀) hl).2
      rw [he, mul_add, ← integral_const_mul, mul_left_comm (Cap.outside ε z) (b z)]
      refine congrArg (_ + ·) (integral_congr_ae (.of_forall fun q => ?_))
      exact mul_left_comm _ _ _
    simp [Cap.outside_zero hε hz, regularPart]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
