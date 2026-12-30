module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Ratio

/-! Integrals, columns, and support of the common exterior extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin

open Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open Reflect (slice partialField windowField)
open Reflect.Trial (Admissible payment payment_mono)
open Meet.Reading (project fiber)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {p : Letters A}
    {R N r n m l : ℕ} {i : Site} {D : ℝ} {ξ : Word A R → Word A R → ℝ}

/-- Enlarge both words with the same exterior. -/
def inflate (p : Letters A) (h : box R ⊆ box N) (ξ : Word A R → Word A R → ℝ)
    (u v : Word A N) : ℝ :=
  ∑ x with plug x v = u, ξ x (project h v) * weight p (project h v) v

theorem inflate_column_sum (p : Letters A) (h : box R ⊆ box N) (ξ : Word A R → Word A R → ℝ)
    (v : Word A N) (F : Word A N → ℝ) :
    ∑ u, inflate p h ξ u v * F u =
    ∑ x, ξ x (project h v) * weight p (project h v) v * F (plug x v) := by
  simp only [inflate,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]

theorem inflate_payment (p : Letters A) (h : box R ⊆ box N) (ξ : Word A R → Word A R → ℝ)
    (F : Word A N → Word A N → ℝ) :
    payment (inflate p h ξ) F =
    payment ξ (fun x z => ∑ v with project h v = z, weight p z v * F (plug x v) v) := by
  unfold payment
  rw [sum_comm]
  simp_rw [inflate_column_sum p h ξ]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_fiberwise univ (project h) (fun v : Word A N =>
    ξ x (project h v) * weight p (project h v) v * F (plug x v) v)]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2,mul_assoc]

theorem inflate_nonneg (hp : ∀ S x, 0 < entries p S x) (h : box R ⊆ box N)
    (hξ : ∀ x z, 0 ≤ ξ x z) (u v : Word A N) : 0 ≤ inflate p h ξ u v :=
  sum_nonneg fun _ _ => mul_nonneg (hξ _ _) (weight_pos hp _ _).le

theorem inflate_column (hp : ∀ S x, 0 < entries p S x) (h : box R ⊆ box N)
    (hξ : ∀ z, ∑ x, ξ x z ≤ D * entries p (box R) z) (v : Word A N) :
    ∑ u, inflate p h ξ u v ≤ D * entries p (box N) v := by
  have he := inflate_column_sum p h ξ v (fun _ => 1)
  simp only [mul_one,← sum_mul] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_right (hξ _) (weight_pos hp _ _).le).trans_eq ?_
  rw [weight,mul_assoc,mul_div_cancel₀ _ (hp _ _).ne']

theorem inflate_outer [Nonempty A] (p : Letters A) (h : box R ⊆ box N)
    (hξ : ∀ x z, ξ x z ≠ 0 → ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j)
    (u v : Word A N) (hu : inflate p h ξ u v ≠ 0) :
    ∀ j ∉ box r, Carrier.extend u j = Carrier.extend v j := by
  by_contra he
  refine hu (sum_eq_zero fun x hx => ?_)
  suffices ξ x (project h v) = 0 by rw [this,zero_mul]
  by_contra hx'
  exact he ((mem_filter.mp hx).2 ▸ plug_match h (hξ x _ hx') (v := v) rfl)

theorem inflate_left [MeasurableSingletonClass A] (hp : ∀ S x, 0 < entries p S x)
    (h : box R ⊆ box N) (ξ : Word A R → Word A R → ℝ) (F : Word A N → ℝ) (G : Word A R → ℝ)
    (he : ∀ x v, F (plug x v) = G x) :
    payment (inflate p h ξ) (fun u _ => F u) = payment ξ (fun x _ => G x) := by
  rw [inflate_payment]
  refine congrArg (payment ξ) (funext fun x => funext fun z => ?_)
  simp only [he,← sum_mul,weight_total hp h,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin
end
