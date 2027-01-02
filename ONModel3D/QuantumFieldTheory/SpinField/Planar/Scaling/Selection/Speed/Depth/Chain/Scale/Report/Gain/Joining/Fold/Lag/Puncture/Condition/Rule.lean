module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each admissible cylinder the real comparison and all signed coefficients use the same shell. The choice of deletion strip is postponed until the two private supports are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

open Filter Real Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Erase (inputs)
open scoped Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m B j k : ℕ} {K : Channel (width m) A} {S : Finset Site}
    {l : Filter ℕ} {N : ℕ → ℕ} {U : ℤ → Expansion ℕ A X}

structure Rule (Q : Model (↥S → A)) (K : Channel (width m) A) (B j k : ℕ)
    (Z : ℝ) : Prop where
  large : 64 ≤ Z
  order : (k+1:ℝ) ≤ Z
  budget : Budget Q k Z
  strips : ∀ {t H : ℕ} {u : Site}, Strip.Range B j t H u S →
    ∀ (a : inputs K (Survey.ring u H) t ⊆ S) (L : Strip H)
      {I J : Type} [Fintype I] [Fintype J] (P : Kernel (↥S → A) I)
      (V : Kernel (↥S → A) J), L.Sides m t u P.prob V.prob →
      Small Q (channel K a) P V k Z

theorem price_le {Ω I : Type} [Fintype Ω] [Fintype I] (Q : Model Ω)
    (P : Kernel Ω I) {r p : ℕ} (k : ℕ) (h : r ≤ p) :
    Q.price P k r ≤ Q.price P k p :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg ..)) h) (Q.charge_nonneg ..)

set_option maxHeartbeats 1800000 in
theorem uniform (h : Strip.Estimates l N K U) (hb : Survey.Broad l N U) (B k : ℕ) :
    ∃ C > (0:ℝ), ∀ D ≥ C, ∀ᶠ z in late l N, ∀ h₀ : Baseline U z.1 (-(z.2:ℤ)),
      ∀ x : X, ‖x‖ ≤ 1 → ∀ S ⊆ box (Probe.size B z.2),
      Rule (table h₀ S x) K B z.2 k (exp (D*z.2)) := by
  obtain ⟨C,hC,hb'⟩ := hb k ((k+1)*36) B
  refine ⟨C,hC,fun D hD => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (256*D)
  have hv := later_iff.mpr (h.variation M B)
  have he := eventually_all_finset (range (k+1)) |>.mpr
    (fun i _ => later_iff.mpr (h.determinant i M B))
  have hd := hC.trans_le hD
  filter_upwards [later_iff.mpr hb',hv,he,late_high.eventually (Leaf.absorb hd 64),
    late_high.eventually (Leaf.absorb hd (k+1:ℝ))] with z hb₁ h₁ h₂ h₃ h₄ h₀ x hx S hs
  have ht : exp (-(M:ℝ)*z.2) ≤ (exp (D*z.2)^256)⁻¹ := by
    rw [← exp_natCast_mul,← exp_neg,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (α := ℝ) z.2)]
  refine ⟨h₃,h₄,?_,?_⟩
  · intro I _ P n hn
    refine (price_le _ _ k hn).trans ?_
    rw [table_price]
    exact (hb₁ x hx S hs P.prob P.privateLaw).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)))
  intro t H u hU a L I J _ _ P V hpv
  constructor
  · rw [variation_eq]
    exact (h₁ hU a L P.prob V.prob hpv).trans ht
  intro i hi
  rw [component_eq]
  exact (h₂ i (mem_range_succ_iff.mpr hi) x hx hU a L P.prob V.prob hpv).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
