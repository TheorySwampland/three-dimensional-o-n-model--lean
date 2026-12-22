module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Price
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Read the cell on a finite measure without dividing by its total
mass. The time at a single site lies in the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg Filter MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {B : Finset Site} {m l : ℕ}

structure Clock (Ω : Type) [MeasurableSpace Ω] where
  w : Site → Ω → ℝ
  bound : ∀ x s, w x s ∈ Set.Icc (0:ℝ) 1
  meas : ∀ x, Measurable (w x)

namespace Clock

variable (F : Clock Ω)

def spent (B : Finset Site) (s : Ω) := ∑ x ∈ B, F.w x s

theorem nonneg (B : Finset Site) (s : Ω) : 0 ≤ F.spent B s :=
  Finset.sum_nonneg fun x _ => (F.bound x s).1

theorem le_card (B : Finset Site) (s : Ω) : F.spent B s ≤ B.card := by
  simpa only [spent,nsmul_eq_mul,mul_one] using! B.sum_le_card_nsmul
    (fun x => F.w x s) (1:ℝ) (fun _ _ => (F.bound _ s).2)

theorem measurable (B : Finset Site) : Measurable (F.spent B) :=
  B.measurable_sum (f := F.w) fun x _ => F.meas x

def power (μ : Measure Ω) (B : Finset Site) (m : ℕ) :=
  ∫ s, (F.spent B s)^m ∂μ

theorem power_nonneg (μ : Measure Ω) (B : Finset Site) (m : ℕ) :
    0 ≤ F.power μ B m := integral_nonneg fun s => pow_nonneg (F.nonneg _ s) _

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integrable_power (B : Finset Site) (m : ℕ) :
    Integrable (fun s => (F.spent B s)^m) μ := by
  refine (integrable_const ((B.card:ℝ)^m)).mono'
    ((F.measurable B).pow_const m).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (F.nonneg _ s) _)]
  exact pow_le_pow_left₀ (F.nonneg _ s) (F.le_card _ s) _

theorem integrable_prod (x : Fin m → Site) :
    Integrable (fun s => ∏ i, F.w (x i) s) μ := by
  refine (integrable_const (1:ℝ)).mono' (Finset.measurable_prod Finset.univ
    (f := fun i => F.w (x i)) (fun _ _ => F.meas _)).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => (F.bound (x i) s).1))]
  exact Finset.prod_le_one₀ (fun _ _ => (F.bound _ s).1) (fun _ _ => (F.bound _ s).2)

theorem first (B : Finset Site) :
    F.power μ B 1 = ∑ x ∈ B, ∫ s, F.w x s ∂μ := by
  simp only [power,pow_one,spent]
  refine integral_finsetSum _ fun x _ => ?_
  simpa [spent] using F.integrable_power μ {x} 1

theorem crude (B : Finset Site) (hm : 0 < m) :
    F.power μ B m ≤ (B.card:ℝ)^(m-1) * F.power μ B 1 := by
  rw [power,power,← integral_const_mul]
  refine integral_mono (F.integrable_power _ _ _) ((F.integrable_power _ _ _).const_mul _) ?_
  intro s
  simp only [pow_one]
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (F.nonneg _ s) (F.le_card _ s) _)
    (F.nonneg _ s)

end Clock

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
