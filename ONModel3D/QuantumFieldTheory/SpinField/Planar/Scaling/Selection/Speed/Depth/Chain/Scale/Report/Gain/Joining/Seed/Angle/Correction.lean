module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Joint
import Mathlib.Tactic.Positivity

/-! Price one grouped correction by summing the corner errors of
its fine cells. Only the clipping residual uses a moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable (c : Chart A L m R u n t ℓ)

open Reflect.Trial (loss_nonneg loss_sum_mean loss_test loss_sub loss_abs)
open Recovery.Layer.Band.Tree (grid)
open Critical.Cut (box_subset)

def pieces (m n ℓ : ℕ) := ((box m).card:ℝ) * (8*(box (combine n m+2*ℓ)).card+3)

variable {c} {q : Word (Word A m) R → ℝ} {E : ℝ} {i : Site}

theorem Joint.cell (h : c.Joint q E) (hi : i ∈ box (combine n m)) :
    ∑ x, q x * ∫ σ, Reflect.Trial.loss
      (residual c.P c.μ.toMeasure (combine u m) t (combine n m) ℓ i (flat x) σ)
      ∂(c.posterior x).toMeasure ≤ (8*(box (combine n m+2*ℓ)).card+3)*E := by
  let F (y : Word A (combine R m) × Ω) :=
    residual c.P c.μ.toMeasure (combine u m) t (combine n m) ℓ i y.1 y.2
  have hm : Measurable F := measurable_from_prod_countable_right
    (residual_measurable c.reported c.μ.toMeasure _ _ _ _ _)
  exact (h.average (loss_test hm)).symm.trans_le
    (corner_bound c.reported h.accurate h.truncates hi (by have := h.short; omega) h.short)

theorem Joint.correction_bound (h : c.Joint q E) (hi : i ∈ box n) :
    ∑ x, q x * ∫ σ, Reflect.Trial.loss (c.correction i x σ) ∂(c.posterior x).toMeasure ≤
      pieces m n ℓ * E := by
  let F (a : ↥(box m)) (x : Word (Word A m) R) :=
    residual c.P c.μ.toMeasure (combine u m) t (combine n m) ℓ (child m i a) (flat x)
  calc
    _ ≤ ∑ x, q x * ∑ a, ∫ σ, Reflect.Trial.loss (F a x σ) ∂(c.posterior x).toMeasure := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (h.original x)
      exact loss_sum_mean univ (fun a => F a x) fun a _ =>
        residual_measurable c.reported c.μ.toMeasure _ _ _ _ _ _
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ ((8*(box (combine n m+2*ℓ)).card+3:ℝ)*E)
        (fun a _ => h.cell (i := child m i a) (grid n m (⟨i,hi⟩,a)).property)).trans_eq ?_
      rw [nsmul_eq_mul,card_univ,Fintype.card_coe,pieces,mul_assoc]

theorem Joint.gap_bound (h : c.Joint q E) (hi : i ∈ box n) (hM : 0 ≤ M)
    {B : ℝ} (hc : ∑ x, q x * ∫ σ, |c.raw i x σ - c.left M i x σ| ∂(c.posterior x).toMeasure ≤ B) :
    ∑ x, q x * ∫ σ, Reflect.Trial.loss (c.gap M i x σ) ∂(c.posterior x).toMeasure ≤
      B + pieces m n ℓ * E := by
  refine le_trans ?_ (add_le_add hc (h.correction_bound hi))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.original x)
  have hm : Measurable (c.correction i x) := Finset.measurable_fun_sum _ fun _ _ =>
    residual_measurable c.reported c.μ.toMeasure _ _ _ _ _ _
  have hv := (loss_test hm).integrable (c.posterior x).toMeasure
  have hu : Integrable (fun σ => Reflect.Trial.loss (c.raw i x σ - c.left M i x σ)) (c.posterior x).toMeasure :=
    (loss_test ((c.raw_measurable i x).sub (c.left_test hM i x).1)).integrable
    (c.posterior x).toMeasure
  refine le_trans (b := (∫ σ, Reflect.Trial.loss (c.raw i x σ - c.left M i x σ)
    ∂(c.posterior x).toMeasure) + ∫ σ, Reflect.Trial.loss (c.correction i x σ) ∂(c.posterior x).toMeasure)
    ?_ (add_le_add ?_ le_rfl)
  · rw [← integral_add hu hv]
    exact integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (hu.add hv)
      (.of_forall fun _ => loss_sub _ _)
  · obtain ⟨b,hb⟩ := rungAt_test (R := combine R m) c.reported ℓ
    have ht : Stress.Fixed.Gap.Report.Test (c.raw i x)
        (|c.W i (Carrier.extend x i)| + ∑ _a : ↥(box m), b) :=
      ⟨c.raw_measurable i x,fun σ => (abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => (hb _ _).2 σ)))⟩
    exact integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _)
      (((ht.integrable _).sub ((c.left_test hM i x).integrable _)).abs)
      (.of_forall fun _ => loss_abs _)

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
