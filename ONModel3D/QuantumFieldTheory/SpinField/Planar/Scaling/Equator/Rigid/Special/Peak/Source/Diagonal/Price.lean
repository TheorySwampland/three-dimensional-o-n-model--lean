module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same pair estimate applies to the endpoint-subtracted
integrand, even with other motion parameters already integrated.
The exceptional sets are chosen independently of the tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos
open Insertion (regularPart loss separation_bound)

theorem price_measurable (C : ℝ) : Measurable (Function.uncurry (price C)) := by
  have h := (smooth_weight 3).continuous.measurable
  have hu : Measurable (fun p : Point 2 × Point 2 => Cap.singular (chord p.1 p.2)) :=
    Cap.measurable_chord.pow_const _
  have hv : Measurable (fun p : Point 2 × Point 2 => Cap.singular (chord 0 p.2)) :=
    ((Cap.measurable_pole 0).pow_const (-(13/8) : ℝ)).comp measurable_snd
  exact (((h.comp measurable_fst).mul_const C).mul (h.comp measurable_snd)).mul (hv.add hu)

variable {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C : ℝ}
    {q z : Point 2}

namespace Representation

variable (h : Representation F d T ε C K m)

include h

theorem price_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] :
    ∀ᵐ v ∂(μ.prod (volume : Measure (Point 2))).prod volume,
      |K v.2 v.1.2| ≤ price C v.2 v.1.2 ∧ v.1.2 ≠ 0 ∧ v.1.2 ≠ v.2 := by
  have hs : MeasurableSet {a : Point 2 × Point 2 |
      |K a.1 a.2| ≤ price C a.1 a.2 ∧ a.2 ≠ 0 ∧ a.2 ≠ a.1} :=
    (measurableSet_le h.measured.abs (price_measurable C)).inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_eq_fun measurable_snd measurable_fst).compl)
  have ha : ∀ᵐ q ∂volume, ∀ᵐ z ∂volume,
      |K z q| ≤ price C z q ∧ q ≠ 0 ∧ q ≠ z := by
    refine (Measure.ae_ae_comm (p := fun z q =>
      |K z q| ≤ price C z q ∧ q ≠ 0 ∧ q ≠ z) hs).mp (.of_forall fun z => ?_)
    filter_upwards [h.body z, volume.ae_ne 0, volume.ae_ne z] with q h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have hp : Measurable (fun x : (X × Point 2) × Point 2 => (x.2, x.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  exact (Measure.ae_prod_iff_ae_ae (hp hs)).mpr (Measure.quasiMeasurePreserving_snd.ae ha)

theorem residual_bound (hq : q ≠ 0) (hz : q ≠ z) (hk : |K z q| ≤ price C z q)
    (b : Point 2 → ℝ) :
    |regularPart ε b z (K z) q| ≤ density 3 z * C * density 3 q *
      loss ε * Cap.oscillation z b q := by
  have hm := mul_nonneg (mul_nonneg (density_pos 3 z).le h.cost) (density_pos 3 q).le
  rcases le_total ε (chord 0 z) with hu | hu
  · exact separation_bound h.positive hu hm hq hz hk b
  rw [h.separated z hu, regularPart, Pi.zero_apply, mul_zero, abs_zero]
  exact mul_nonneg (mul_nonneg hm (zero_le_one.trans (Insertion.loss_one h.positive)))
    (Cap.oscillation_nonneg _ _ _)

theorem residual_ae (z : Point 2) :
    ∀ᵐ q ∂volume, ∀ b : Point 2 → ℝ, |regularPart ε b z (K z) q| ≤
      density 3 z * C * density 3 q * loss ε * Cap.oscillation z b q := by
  filter_upwards [h.body z, volume.ae_ne 0, volume.ae_ne z] with q h₁ h₂ h₃
  exact h.residual_bound h₂ h₃ h₁

end Representation


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
