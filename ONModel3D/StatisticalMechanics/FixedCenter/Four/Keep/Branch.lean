module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Radius
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Amount

/-! Change one retained branch in two steps. The Bessel comparison is
used only along the change of the radius history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

variable {P Q : Side E → Row m} {i : Side E}

theorem close {M : ℕ} (a : Scale m Δ b C δ) (hp : Valid P) (hq : Valid Q)
    (h : Change b C δ M (P i) (Q i)) (he : ∀ j, j ≠ i → P j = Q j) :
    Likelihood.Close Δ (16*b) i (terminal P P) (terminal P Q) (rate Δ P) (rate Δ Q) := by
  have hd : 0 ≤ 16*b := mul_nonneg (by norm_num) a.nonneg
  refine ⟨a.step, a.short, hd, terminal_nonneg hp hp, terminal_nonneg hp hq,
    rate_nonneg a.step hp, rate_nonneg a.step hq, ?_, ?_, ?_, ?_,
    h.safe.lower a.step, h.safe'.lower a.step, Likelihood.rate_close h.safe h.safe'
      a.step hd h.distance⟩
  · rw [terminal, terminal, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Likelihood.last_le h.safe' hd h.distance) (hp i).1
  · rw [terminal, terminal, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Likelihood.last_le h.safe hd
      (fun j => (abs_sub_comm _ _).trans_le (h.distance j))) (hp i).1
  · exact fun j hj => by rw [terminal, terminal, he j hj]
  · exact fun j hj k => by simp only [rate, he j hj]

variable [Fintype V] [Fintype E] (u v : E → V) (t : E → ℝ) (n : Flow (Side E))

theorem density_nonneg (hΔ : 0 < Δ) (hp : Valid P) :
    0 ≤ density u v t n Δ P :=
  value_nonneg u v t n (terminal_nonneg hp hp) (rate_nonneg hΔ hp)

theorem branch (a : Scale m Δ b C δ) (hp : Valid P) (hq : Valid Q)
    (h : Change b C δ (Arrow.total n i) (P i) (Q i)) (he : ∀ j, j ≠ i → P j = Q j) :
    density u v t n Δ P ≤ Real.exp 30000 * density u v t n Δ Q := by
  have hx := close a hp hq h he
  have h₁ := hx.bound u v t n (zero_le_one.trans a.large) (h.mixed_le hp) h.count
  have h₂ := value_bound u v t n hx.hk' (terminal_nonneg hq hq) hx.hc'
    (fun j hj => by rw [terminal, terminal, he j hj]) (h.abs_terminal hq)
    (h.relative a hp hq) (a.count h.count)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [a.exponent]))
    (density_nonneg u v t n a.step hq)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
