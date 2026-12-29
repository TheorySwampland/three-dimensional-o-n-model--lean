module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Panel

/-! Iterate the true finite posterior along a common stretch.
The cutoff and dual moment do not grow with the number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open UniqueCFT.Report Reference
open Meet.Reading (record positive project)
open Meet.Clipping (direct)
open Meet.Taylor (direction kernel loss table)
open Meet.Coefficient (feedback)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {S V : Finset Site} {p q : ℕ → Letters A}
    {r d M κ : ℝ} {k J a n t : ℕ}

open Finset

variable (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (h : S ⊆ V) (hK : K.support S ⊆ V)
    (f : (↥S → A) → ℝ)

def iterate : ℕ → (↥S → A) → ℝ
  | 0 => f
  | j+1 => predict (positive (hq j) hκ) h hK (iterate j)

theorem bound (hf : ∀ x, |f x| ≤ M) (i : ℕ) :
    ∀ x, |iterate hκ hq h hK f i x| ≤ M := by
  induction i with
  | zero => exact hf
  | succ i ih => exact predict_bound (positive (hq i) hκ) h hK ih

theorem propagate (hr : 1 ≤ r) (hs : ∀ j < t, K.push (q j) = q (j+1))
    (hf : (table (q 0) (positive (hq 0) hκ) S).mean (fun x => |f x|^r) ≤ 2)
    (i : ℕ) (hi : i ≤ t) :
    (table (q i) (positive (hq i) hκ) S).mean
      (fun x => |iterate hκ hq h hK f i x|^r) ≤ 2 := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [iterate]
    exact predict_moment (positive (hq i) hκ) h hK _ (hs i hi) hr (ih (by omega))

def expansion (p : ℕ → Letters A) (t : ℕ) :=
  direct (record (p t) (q t) S) (iterate hκ hq h hK f t) +
    ∑ j ∈ range t, variation (p j) (positive (hq j) hκ) h hK
      (iterate hκ hq h hK f j)

theorem telescope (hp : ∀ j, Lower (p j) κ)
    (h : S ⊆ box n) (hK : K.support S ⊆ box n)
    (hs : ∀ j < t, K.push (p j) = p (j+1) ∧ K.push (q j) = q (j+1))
    (hr : (k:ℝ).HolderConjugate r) (hJ : k ≤ J) (hd : 0 < d)
    (ha : ∀ j < t, distance (2*J) a (p j) (q j) ≤ d)
    (hf : (table (q 0) (positive (hq 0) hκ) S).mean (fun x => |f x|^r) ≤ 2)
    (hb : ∀ x, |f x| ≤ M) :
    let z := loss κ (box n) * ((1+(n:ℝ))^a * d)
    |direct (record (p 0) (q 0) S) f - expansion hκ hq h hK f p t| ≤
      t * (120*z^2 + 12*M*z^(2*J)) := by
  intro z
  let F := iterate hκ hq h hK f
  let Δ (i : ℕ) := direct (record (p i) (q i) S) (F i)
  let V (i : ℕ) := variation (p i) (positive (hq i) hκ) h hK (F i)
  let B := 120*z^2 + 12*M*z^(2*J)
  have he (i : ℕ) (hi : i < t) : |Δ i - Δ (i+1) - V i| ≤ B := by
    have hm := propagate (t := t) hκ hq h hK f hr.symm.lt.le (fun j hj => (hs j hj).2) hf i hi.le
    have ht := step hκ (hp i) (hq i) hr hJ hd (ha i hi) h hK hm (bound hκ hq h hK f hb i)
    dsimp only at ht
    rw [(hs i hi).1,(hs i hi).2] at ht
    exact ht
  have hh := (abs_sum_le_sum_abs (fun i => Δ i - Δ (i+1) - V i) (range t)).trans
    (sum_le_sum fun i hi => he i (mem_range.mp hi))
  rw [sum_sub_distrib,sum_range_sub',sum_const,card_range,nsmul_eq_mul,sub_sub] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
end
