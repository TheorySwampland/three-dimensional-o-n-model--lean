module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Order.Cone

/-! A local cost can be charged to the matching full word on the
right when its window misses the modified core. Interior costs
instead use only the small-word law on the left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Finset MeasureTheory Reference
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (excess excess_mean loss_nonneg loss_test clip_test)
open Real (exp log)
open scoped Classical

open StatisticalMechanics (move)
open Reflect.Trial (payment payment_mono slice_agree misses_inner)

variable {A : Type} [Nonempty A] [Fintype A] {m n u r R : ℕ} {B : ℝ}
    {q : Table A} {i v : Site} {ξ : Word A R → Word A R → ℝ}

def Marginal (q : Table A) (v i : Site) (m R : ℕ) : Prop :=
  ∀ y, (∑ x with Reflect.slice i m x = y, q v R x) = q (v+i) m y

def Restricted (i : Site) (m u : ℕ) (G : Word A R → Word A R → ℝ) : Prop :=
  ∀ x y z t, (∀ j ∈ StatisticalMechanics.move i (box m), Carrier.extend x j = Carrier.extend y j) →
    (z = t ∨ StatisticalMechanics.move i (box m) ⊆ box u) → G x z = G y t

namespace Eligible

theorem right (h : Eligible q v m r n B ξ) {F : Word A R → ℝ} (hn : ∀ z, 0 ≤ F z) :
    payment ξ (fun _ z => F z) ≤ B * ∑ z, q v R z * F z := by
  rw [payment,sum_comm,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2.2.1 z) (hn z)

theorem left (h : Eligible q v m r n B ξ) (hi : i ∈ box n) (hq : Marginal q v i m R)
    {F : Word A R → ℝ} (hn : ∀ x, 0 ≤ F x)
    (he : ∀ x y, (∀ j ∈ StatisticalMechanics.move i (box m), Carrier.extend x j = Carrier.extend y j) → F x = F y) :
    payment ξ (fun x _ => F x) ≤ B * ∑ x, q v R x * F x := by
  let g := Reflect.slice (A := A) (R := R) i m
  rw [payment,← sum_fiberwise univ g (fun x => ∑ z, ξ x z * F x),
    ← sum_fiberwise univ g (fun x => q v R x * F x),mul_sum]
  refine sum_le_sum fun y _ => ?_
  let X := univ.filter fun x => g x = y
  rcases X.eq_empty_or_nonempty with hx | ⟨a,ha⟩
  · unfold X at hx
    rw [hx,sum_empty,sum_empty,mul_zero]
  have hv (x : Word A R) (hx : x ∈ X) : F x = F a :=
    he x a (slice_agree ((mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm))
  calc
    _ = (∑ x ∈ X, ∑ z, ξ x z) * F a := by
      rw [sum_mul]
      exact sum_congr rfl fun x hx => by rw [hv x hx,sum_mul]
    _ ≤ B * q (v+i) m y * F a := mul_le_mul_of_nonneg_right (h.2.2.2 i hi y) (hn a)
    _ = _ := by
      rw [← hq y,mul_assoc,sum_mul]
      exact congrArg (B * ·) (sum_congr rfl fun x hx => by rw [hv x hx])

theorem restricted (h : Eligible q v m r n B ξ) (hi : i ∈ box n) (hq : Marginal q v i m R)
    (hw : r+2*m ≤ u) {G : Word A R → Word A R → ℝ} (hg : ∀ x, 0 ≤ G x x)
    (hG : Restricted i m u G) :
    payment ξ G ≤ B * ∑ x, q v R x * G x x := by
  by_cases hc : StatisticalMechanics.move i (box m) ⊆ box u
  · refine le_trans ?_ (h.left hi hq hg fun x y he => hG x y x y he (.inr hc))
    exact payment_mono h.1 fun x z _ => (hG x x z x (fun _ _ => rfl) (.inr hc)).le
  refine le_trans ?_ (h.right hg)
  have he := disjoint_left.mp (misses_inner hw hc)
  exact payment_mono h.1 fun x z hx =>
    (hG x z z z (fun j hj => h.2.1 x z hx j (he hj)) (.inl rfl)).le

end Eligible
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
