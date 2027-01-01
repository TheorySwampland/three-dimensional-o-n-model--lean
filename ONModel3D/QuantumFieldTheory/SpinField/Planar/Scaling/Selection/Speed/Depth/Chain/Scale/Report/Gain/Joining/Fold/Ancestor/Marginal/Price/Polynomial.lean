module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Price.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extract one power of the true error before taking a common polynomial bound. No bound on the number of outcomes enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Price

open Finset
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {m k N a b : ℕ} {D L c ε : ℝ}

theorem residual (k N : ℕ) (hL : 0 < L) (hD : 1 ≤ D) (hc : 0 < c)
    (he : 0 ≤ ε) (hε : ε ≤ D) :
    Correction.error k N c L D ε ≤ major k N L D * (ε + exp (-(c*N))) := by
  let t := exp (-(c*N))
  let b := (k+1:ℝ)*(2*(Panel.price k N c L D ε + Panel.price k N c L D ε))
  let u := multiplier k N L D
  have hD' := zero_lt_one.trans_le hD
  have hm := Panel.price_pos k N c hL hD he
  have hb : 0 ≤ b := by unfold b;positivity
  have hu : 0 ≤ u := by unfold u multiplier;positivity
  have hv := Sheet.fee_pos k N hD'
  have ht : 0 < t := Real.exp_pos _
  have ht' : t ≤ 1 := Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have h₁ : b ≤ u * (ε+t) := by
    dsimp only [b,u,Panel.price,multiplier,t]
    have hs : 0 ≤ L*D^(k+1)*ε + exp (-(c*N)) := by positivity
    rw [← two_mul]
    simp only [mul_assoc]
    gcongr
    nlinarith only [hs]
  have h₂ : b ≤ u*2*D := h₁.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hu)
  change Sheet.fee k N D * ((k:ℝ) * ((1+b)^(k+1) * (2*b))) ≤ _
  refine le_trans (b := Sheet.fee k N D * ((k:ℝ) * ((1+u*2*D)^(k+1)*(2*(u*(ε+t)))))) ?_ ?_
  · gcongr
  unfold major u t
  exact le_of_eq (by ring)

theorem polynomial (m k : ℕ) (hL : 0 < L) (hc : 0 < c) :
    ∃ a : ℕ, ∃ C > (0:ℝ), ∀ N D, 1 ≤ D →
      Sheet.budget k (combine N m) D ≤ C * (1+(N:ℝ))^a * D^a ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ D → Correction.error k N c L D ε ≤
        C * (1+(N:ℝ))^a * D^a * (ε + exp (-(c*N))) := by
  have hB := cost k m
  have hE := major_growth k hL
  obtain ⟨a,C,hC,h⟩ := hB.add hE
  obtain ⟨_,_,_,hB⟩ := hB
  obtain ⟨_,_,_,hE⟩ := hE
  refine ⟨a,C,hC,fun N D hd => ?_⟩
  have he := (h N D hd).2
  rw [size,mul_pow,← mul_assoc] at he
  exact ⟨(le_add_of_nonneg_right (hE N D hd).1).trans he,fun ε h₀ h₁ =>
    (residual k N hL hd hc h₀ h₁).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (hB N D hd).1).trans he) (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Price
end
