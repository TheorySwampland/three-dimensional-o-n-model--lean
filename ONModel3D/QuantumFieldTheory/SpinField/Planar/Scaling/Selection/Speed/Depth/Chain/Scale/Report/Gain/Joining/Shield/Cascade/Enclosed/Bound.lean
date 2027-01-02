module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Assembly
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

/-! With a positive budget, one weak-limit mirror test and the individual child bounds suffice for every sufficiently fine mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Recovery.Strong
open Stress.Fixed
open Stress.Fixed.Gap.Compact (ApartAt ProductControl)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
    {X : ι → Field 2 → ℝ} {u : ι → ℝ} {A : ℝ}

open Letter.Packet.Field

theorem island_bound (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ K ≥ C, ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {p B : ℝ},
      IsFreeBoundaryState betaChi ν → 0 < p → 0 ≤ B → Shell.Transfers ν p B →
      ∀ {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing} {μ : FieldLaw 2},
      IsRawField S → Vanishing a → Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ) →
      ∀ {ι : Type} [Fintype ι] {x : ι → Point 2} {r R : ι → Spacing}
      {X : ι → Field 2 → ℝ} {c : Point 2} {v V : Spacing} {F : Field 2 → ℝ},
      (∀ i, (r i).val < (R i).val) →
      (∀ i, Exterior.Cylinder {w | Critical.Interaction.radius (w - x i) < (r i).val} (X i)) →
      (∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) →
      v.val < V.val → Exterior.Cylinder {w | Critical.Interaction.radius (w-c) < v.val} F →
      (∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) →
      (Pairwise fun i j => 30*((R i).val + (R j).val) <
        Critical.Interaction.radius (x i - x j)) →
      (∀ i, Critical.Interaction.radius (x i - c) + 8*(R i).val < V.val) →
      ∀ L : Spacing, ∀ t ≥ (1:ℝ), 2*V.val < L.val → t*V.val < L.val →
      ∀ u : ι → ℝ, (∀ i, ∀ᶠ k in atTop,
        prediction (island S z (a k) (x i) (X i)) (extent (a k) (R i)) ≤ u i) →
      ∀ δ : ℝ, 0 < δ*(K^Fintype.card ι * ∏ i, u i) →
      Real.sqrt (∫ ω, (F * ∏ i, X i) (Annulus.move (-c) ω) *
        (F * ∏ i, X i) (Annulus.move (-c) (reflect V.val ω)) ∂μ.toMeasure)
        ≤ δ*(K^Fintype.card ι * ∏ i, u i) →
      ∀ᶠ k in atTop, prediction (island S z (a k) c (F * ∏ i, X i)) (extent (a k) L) ≤
        B * (t^(-p) + 2*δ) * (K^Fintype.card ι * ∏ i, u i) := by
  obtain ⟨C,hC,h⟩ := island_transfer ht
  refine ⟨C,hC,?_⟩
  intro K hK ν p B hν hp hB hT S a z μ hS ha hl ι hι x r R X c v V F
    hr hx hX hv hf hF hsep hin L t ht hV htV u hu δ hδ hm
  let w := fun i => (K/C)*u i
  have hw (i) : ∀ᶠ k in atTop,
      prediction (island S z (a k) (x i) (X i)) (extent (a k) (R i)) ≤ w i := by
    filter_upwards [hu i] with k hk
    exact hk.trans (le_mul_of_one_le_left ((prediction_nonneg ..).trans hk)
      ((one_le_div hC).mpr hK))
  have hpay : C^Fintype.card ι * (∏ i, w i) = K^Fintype.card ι * ∏ i, u i := by
    unfold w
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← mul_assoc,
      ← mul_pow,mul_div_cancel₀ _ hC.ne']
  have hc := parent_cylinder hx hf hv.le (fun i => by
    linarith only [hr i,hin i,show 0 < (R i).val from (R i).property])
  have hm' := (island_mirror hS ha hl c V hc).eventually_lt_const
    (hm.trans_lt (show δ*(K^Fintype.card ι * ∏ i, u i) < 2*δ*(K^Fintype.card ι * ∏ i, u i)
      from by linarith only [hδ]))
  filter_upwards [h hν hp hB hT hS z ha hr hx hX hv hf hF hsep hin,
    expand_extent ha hV,expand_extent ha htV,eventually_all.mpr hw,hm']
    with k hk h₁ h₂ h₃ h₄
  rw [← hpay] at h₄ ⊢
  exact hk _ (by exact_mod_cast h₁) t (zero_lt_one.trans_le ht) h₂ w h₃ δ h₄.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
