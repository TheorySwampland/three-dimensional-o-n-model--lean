module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Collapse

/-! For the truncated absolute value, the cost of replacing
a corner sum is at most the number of rectangles times a uniform
one-rectangle cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]

theorem loss_triangle {F G H : X → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) :
    (∫ x, loss (F x - H x) ∂ρ) ≤
      (∫ x, loss (F x - G x) ∂ρ) + ∫ x, loss (G x - H x) ∂ρ := by
  have hi := (loss_test (hF.sub hG)).integrable ρ
  have hj := (loss_test (hG.sub hH)).integrable ρ
  refine le_trans ?_ (integral_add hi hj).le
  refine integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (hi.add hj) (.of_forall fun x => ?_)
  have hx := loss_add (F x - G x) (G x - H x)
  rw [sub_add_sub_cancel] at hx
  exact hx

theorem loss_sign (g : Fin 3 → Bool) (x : ℝ) : loss (sign g * x) = loss x := by
  rw [loss,abs_mul,abs_sign,one_mul,loss]

theorem cornerSum_difference (d ℓ : ℕ) (F G : Finset Site → ℝ) :
    cornerSum d ℓ F - cornerSum d ℓ G = cornerSum d ℓ (fun T => F T - G T) := by
  simp only [cornerSum,mul_sub,sum_sub_distrib]

theorem cornerSum_loss (d ℓ : ℕ) (F : Finset Site → X → ℝ) (hf : ∀ S, Measurable (F S))
    {E : ℝ} (hE : ∀ S, (∫ x, loss (F S x) ∂ρ) ≤ E) :
    (∫ x, loss (cornerSum d ℓ fun S => F S x) ∂ρ) ≤ (box d).card * (8*E) := by
  let G (v : Site) (g : Fin 3 → Bool) (x : X) := sign g * F (cornerBox ℓ v g) x
  have hm (v g) : Measurable (G v g) := measurable_const.mul (hf _)
  refine (loss_sum_mean (box d) (fun v x => ∑ g, G v g x)
    (fun v _ => Finset.measurable_fun_sum _ fun g _ => hm v g)).trans ?_
  refine (sum_le_card_nsmul _ _ (8*E) fun v _ => ?_).trans_eq (nsmul_eq_mul _ _)
  refine (loss_sum_mean univ (G v) (fun g _ => hm v g)).trans ?_
  refine (sum_le_card_nsmul _ _ E fun g _ => ?_).trans_eq (by simp [nsmul_eq_mul])
  simp only [G,loss_sign]
  exact hE _

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

theorem increment_measurable (P : Sensor A 0 L) (R : ℕ) (T : Finset Site) (i : Site) :
    Measurable (fun q : Word A R × Ω => increment P (Carrier.extend q.1) T i q.2) :=
  measurable_from_prod_countable_right fun x =>
    (measurable_load P (Carrier.extend x) T).sub (measurable_load P (Carrier.extend x) (T.erase i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
