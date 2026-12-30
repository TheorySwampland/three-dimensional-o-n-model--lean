module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Factor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Preserve an integral bound after the first step and under each subsequent transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Reference
open Recovery.Letter (Word)
open Real (exp)

variable {K₀ K C c c₀ d T : ℝ} {k₀ k L' R' L R B D : ℕ}

/-- Combine the inherited error with the cost of the present transfer. -/
theorem combine_bound (hK : 0 ≤ K₀) (hC : 0 ≤ C) (hk : 9 ≤ k) (hc : d ≤ c)
    (he : factor k₀ c₀ L' R' ≤ T * factor k d L R) (h : 2*K₀*T+C ≤ K) :
    2*(K₀*(1+(R':ℝ))^k₀*exp (-(c₀*L'))) + C*(1+(R:ℝ))^9*exp (-(c*L)) ≤
    K*(1+(R:ℝ))^k*exp (-(d*L)) := by
  calc
    _ = 2*(K₀*factor k₀ c₀ L' R') + C*factor 9 c L R := by
      simp only [factor,mul_assoc]
    _ ≤ 2*(K₀*(T*factor k d L R)) + C*factor k d L R :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hK) zero_le_two)
        (mul_le_mul_of_nonneg_left (factor_mono hk hc) hC)
    _ = (2*K₀*T+C) * factor k d L R := by ring
    _ ≤ K * factor k d L R := mul_le_mul_of_nonneg_right h (factor_pos _ _ _ _).le
    _ = _ := by rw [factor,mul_assoc]

variable {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V]
    {p : Letters U} {F : ∀ s, Word U s → ℝ} {q : Letters V} {G : ∀ s, Word V s → ℝ}
    {M' M C₀ C₁ C₂ L₀ L₁ L₂ : ℕ}

/-- From the microscopic potential to the first reported level. -/
theorem Transfer.first (h : Transfer p F q G 1 M' M C₁ L₁ C c)
    (h₀ : Whole p F M' C₀ L₀ K₀ k₀ c₀) (hK : 0 ≤ K₀) (hC : 0 ≤ C)
    (hk : 9 ≤ k) (hk₀ : k₀ ≤ k) (hd : 0 < d) (hc : d ≤ c) (hc₀ : 5*d ≤ c₀)
    (hcost : 2*K₀*(2:ℝ)^k+C ≤ K) (hbox : C₀ ≤ C₂) (hbox' : C₁ ≤ C₂)
    (ht : 16 ≤ L₂) (ht₀ : 5*L₀ ≤ L₂) (ht₁ : L₁ ≤ L₂) :
    Whole q G M C₂ L₂ K k d := by
  intro L hL R hR
  have hr := Radius.first (ht.trans hL)
  have hw := hr.fits ((Nat.mul_le_mul_right _ hbox).trans hR)
  have he := h₀ (L/4) (by omega) _ hw
  apply Strong.mono (h L _ R (ht₁.trans hL) hr ((Nat.mul_le_mul_right _ hbox').trans hR) _ he)
  exact combine_bound hK hC hk hc (factor_first (ht.trans hL) hk₀ hd hc₀) hcost

/-- Repeated transfers use one larger cutoff and the same error constants. -/
theorem Transfer.next (h : Transfer p F q G B M M C₁ L₁ C c)
    (h₀ : Whole p F M C₂ L₂ K k d) (hb : 3 ≤ B) (hC : 0 ≤ C)
    (hk : 9 ≤ k) (hc : d ≤ c) (hcost : 2*C ≤ K)
    (hbox : C₁ ≤ C₂) (ht : 20*D ≤ L₂) (ht₁ : L₁ ≤ L₂)
    (hD : 2*(((2*B:ℕ):ℝ)^k*exp (-(d*D))) ≤ 1/2) :
    Whole q G M C₂ L₂ K k d := by
  intro L hL R hR
  have hr := Radius.later hb (ht.trans hL)
  have he := h₀ (L+D) (by omega) _ (hr.fits hR)
  apply Strong.mono (h L _ R (ht₁.trans hL) hr ((Nat.mul_le_mul_right _ hbox).trans hR) _ he)
  have hK : 0 ≤ K := by linarith only [hC,hcost]
  exact combine_bound hK hC hk hc (factor_later hb)
    (by linarith only [mul_le_mul_of_nonneg_left hD hK,hcost])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
