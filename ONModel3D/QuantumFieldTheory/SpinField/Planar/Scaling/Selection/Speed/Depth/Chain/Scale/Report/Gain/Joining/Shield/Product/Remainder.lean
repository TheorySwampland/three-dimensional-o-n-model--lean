module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Delete the constant coefficient of a terminal test. Shifting the
degree consumes one additional private floor. The resulting estimate
has the first power of the parameter times the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law splice)
open Real (exp)

namespace Letter

private theorem shift_bound {C D r : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (n k : ℕ) :
    D * (coefficient C n (k+1) * r^(k+1)) ≤
      (D*C*((n:ℝ)+1)*r) * (coefficient C (n+1) k * r^k) := by
  let x : ℝ := C * ((n:ℝ)+1+k)
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : x / ((k:ℝ)+1) ≤ C*((n:ℝ)+1) := by
    rw [div_le_iff₀ (by positivity)]
    unfold x
    linarith only [show 0 ≤ C * n * k by positivity]
  calc
    _ = x / ((k:ℝ)+1) * (D*r*(x^k / k.factorial * r^k)) := by
      rw [coefficient,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← add_assoc,
        add_right_comm (n:ℝ) (k:ℝ),pow_succ,pow_succ,← div_div]
      unfold x
      ring
    _ ≤ C*((n:ℝ)+1) * (D*r*(x^k / k.factorial * r^k)) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [coefficient,Nat.cast_succ]; unfold x; ring

variable {I A Ω E Y : Type} [Fintype I] [Fintype A] [DecidableEq I]
    [MeasurableSpace Ω] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {K : Ω → I → Law A}
    {q : Law (I → A)} {κ C a b D r : ℝ} {g : (I → A) → ℝ}

theorem Base.remainder (h : Base ν K q κ) (hg : ∀ w, g w ∈ Set.Icc 0 1)
    (hp : 0 < q.mean g) (n l : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (hc : exp (2*(κ⁻¹*C)*r) ≤ 3/2)
    (μ : ℕ → Measure Y) (T : ℕ → Y → E) (B : ℕ → Y → ℝ)
    (hi : ∀ k, Integrable (B k) (μ k)) (hn : ∀ k y, 0 ≤ B k y)
    (hw : ∀ k, (∫ y, B k y ∂μ k) ≤ D * (coefficient C n k * r^k))
    (he : ∀ k y, ∃ (J : Finset I) (w : I → A) (S : Ω → E) (u : ℝ),
      J.card ≤ l+k ∧
      T k y = (∫ z, (Law.array (K z)).mean (fun v => g (splice J w v)) • S z ∂ν) ∧
      ‖T k y‖ ≤ B k y * exp (-(a*u)) ∧ (∀ z, ‖S z‖ ≤ B k y * exp (b*u)))
    {x : E} (hs : HasSum (fun k => ∫ y, T k y ∂μ k) x) :
    ‖x - ∫ y, T 0 y ∂μ 0‖ ≤ 8*((κ⁻¹)^(l+1)*(D*C*((n:ℝ)+1)*r))*
      exp (2*(κ⁻¹*C)*r*(↑(n+1:ℕ):ℝ))*(q.mean g)^(a/(a+b)) := by
  rw [← hasSum_nat_add_iff' 1,sum_range_one] at hs
  refine h.terminal hg hp (n+1) (l+1) ha hb hC (by positivity) hr hc
    (fun k => μ (k+1)) (fun k => T (k+1)) (fun k => B (k+1))
    (fun _ => hi _) (fun _ => hn _) (fun k => (hw _).trans (shift_bound hC hD hr n k)) ?_ hs
  intro k y
  obtain ⟨J,w,S,u,hj,hu⟩ := he (k+1) y
  exact ⟨J,w,S,u,by omega,hu⟩

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
