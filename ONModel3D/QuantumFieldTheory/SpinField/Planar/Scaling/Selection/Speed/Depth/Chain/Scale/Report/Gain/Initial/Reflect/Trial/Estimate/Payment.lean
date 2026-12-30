module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Row

/-! Sum trial errors against nonnegative pair weights. A bound on
the mean capped excess then controls the mass of violating pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X I : Type} [Fintype X] {ξ F G : X → X → ℝ}

/-- Integral of a real-valued test against finite pair weights. -/
def payment (ξ F : X → X → ℝ) : ℝ := ∑ x, ∑ z, ξ x z * F x z

theorem payment_add (ξ F G : X → X → ℝ) :
    payment ξ (fun x z => F x z + G x z) = payment ξ F + payment ξ G := by
  simp only [payment,mul_add,sum_add_distrib]

theorem payment_scale (ξ : X → X → ℝ) (b : ℝ) (F : X → X → ℝ) :
    payment ξ (fun x z => b * F x z) = b * payment ξ F := by
  simp only [payment,mul_sum,mul_left_comm b]

theorem payment_sum (ξ : X → X → ℝ) (S : Finset I) (F : I → X → X → ℝ) :
    payment ξ (fun x z => ∑ i ∈ S, F i x z) = ∑ i ∈ S, payment ξ (F i) := by
  simp only [payment,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem payment_mono (hξ : ∀ x z, 0 ≤ ξ x z) (h : ∀ x z, ξ x z ≠ 0 → F x z ≤ G x z) :
    payment ξ F ≤ payment ξ G := by
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  by_cases he : ξ x z = 0
  · rw [he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x z he) (hξ x z)

theorem payment_sum_le (hξ : ∀ x z, 0 ≤ ξ x z) (S : Finset I) (H : I → X → X → ℝ)
    (h : ∀ x z, ξ x z ≠ 0 → F x z ≤ ∑ i ∈ S, H i x z)
    {B : ℝ} (hB : ∀ i ∈ S, payment ξ (H i) ≤ B) :
    payment ξ F ≤ S.card * B := by
  refine (payment_mono hξ h).trans ?_
  rw [payment_sum]
  exact (sum_le_card_nsmul _ _ _ hB).trans_eq (nsmul_eq_mul _ _)

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Reference.Letters A} {m r n R : ℕ} {D ε : ℝ} {ζ : Word A R → Word A R → ℝ}

theorem Admissible.markov (hz : Admissible p m r n D ζ) (hD : 0 ≤ D) (hε : 0 < ε)
    (H : Word A R → Word A R → ℝ) (he : payment ζ (fun x z => excess (H x z)) ≤ D*ε^2) :
    pairCost ζ (fun x z => ε < H x z) ≤ D * ε := by
  rcases le_total ε 1 with hs | hs
  · apply (mul_le_mul_iff_right₀ hε).mp
    refine le_trans ?_ (he.trans_eq (by rw [sq,mul_left_comm]))
    rw [pairCost,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    dsimp only
    split
    next h =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_min hs h.le).trans (le_max_right _ _)) (hz.nonneg x z)
    rw [mul_zero]
    exact mul_nonneg (hz.nonneg _ _) (excess_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_right hD hs)
  have h₁ := hz.right (F := fun _ => (1:ℝ)) (fun _ => zero_le_one)
  simp only [mul_one,Meet.Reading.total] at h₁
  refine le_trans ?_ h₁
  exact sum_le_sum fun x _ => sum_le_sum fun z _ => by
    split
    · exact le_rfl
    exact hz.nonneg x z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
