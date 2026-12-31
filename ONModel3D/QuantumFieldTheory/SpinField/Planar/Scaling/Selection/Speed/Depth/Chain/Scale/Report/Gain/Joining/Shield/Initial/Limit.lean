module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Unchanged
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limit in the real test can change the truncation and mesh.
For a given test take this limit before using any estimate involving
the size of a batch. The scalar multiplying the first law retains
the original partition denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Real (exp)
open Filter
open UniqueCFT.Report (Law)
open scoped Topology

variable {A : Type} [Fintype A] {p q q' : Law A} {α χ C ε : ℝ}

def Weighted (α : ℝ) (p q : Law A) (ε χ : ℝ) : Prop :=
  ∀ f : A → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
    |α*p.mean f - q.mean f| ≤ ε * (q.mean f)^χ

theorem Weighted.power (h : Weighted α p q ε χ) (he : 0 ≤ ε) (hu : χ ≤ 1)
    {f : A → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    α * p.mean f ≤ (1+ε) * (q.mean f)^χ := by
  by_cases hp : 0 < q.mean f
  · have ht := Real.rpow_le_rpow_of_exponent_ge hp (q.mean_le (fun z => (hf z).2)) hu
    rw [Real.rpow_one] at ht
    rw [add_mul,one_mul]
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (h f hf))).trans (add_le_add ht le_rfl)
  rw [zero_test hf hp,Law.mean_const,Law.mean_const,mul_zero]
  positivity

theorem Weighted.close (h : Weighted α p q ε χ) (he : 0 ≤ ε) (hχ : 0 ≤ χ)
    (f : A → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    |α * p.mean f - q.mean f| ≤ ε :=
  (h f hf).trans (mul_le_of_le_one_right he (Real.rpow_le_one
    (q.mean_nonneg (fun x => (hf x).1)) (q.mean_le (fun x => (hf x).2)) hχ))

namespace Initial

variable {D n : ℕ} {r y t : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]

theorem weighted (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : multiplier*(y*r) ≤ 1)
    (hl : exp (2*(multiplier*(y*r))*D) ≤ 2) (hc : 0 ≤ C) (ht : t ≤ 1)
    (hq : Difference q' q ε χ)
    (ha : ∀ f : A → ℝ, (∀ i, f i ∈ Set.Icc 0 1) →
      ∃ x z : ι → ℝ, Tendsto x l (𝓝 (α*p.mean f)) ∧ Tendsto z l (𝓝 (q'.mean f)) ∧
      ∀ᶠ i in l, ∃ (X : Type)
        (T : Truncation X (C * (q.mean f)^χ) r D n (x i) (z i)), T.cost y ≤ t) :
    Weighted α p q (9*C*exp ((initialRate (y*r) D + t)*n)/y + ε) χ := by
  intro f hf
  obtain ⟨x,z,hx,hz,hu⟩ := ha f hf
  have hy' := zero_lt_one.trans_le hy
  have hn := q.mean_nonneg fun i => (hf i).1
  have hb : 0 ≤ C * (q.mean f)^χ := by positivity
  have hm : y * |α * p.mean f - q'.mean f| ≤
      9 * (C*(q.mean f)^χ) * exp ((initialRate (y*r) D + t)*n) := by
    refine le_of_tendsto ((hx.sub hz).abs.const_mul y) ?_
    filter_upwards [hu] with i hi
    obtain ⟨X,T,hT⟩ := hi
    exact (T.error hy hr hs hl hb (hT.trans ht)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (add_le_add le_rfl hT)
        (Nat.cast_nonneg n))) (by positivity))
  rw [add_mul,div_mul_eq_mul_div]
  refine (abs_sub_le _ (q'.mean f) _).trans (add_le_add ?_ (hq f hf))
  rw [le_div_iff₀ hy',mul_comm _ y]
  exact hm.trans_eq (by ring)

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
