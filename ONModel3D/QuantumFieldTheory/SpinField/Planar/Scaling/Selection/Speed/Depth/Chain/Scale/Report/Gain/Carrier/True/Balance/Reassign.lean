module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Assign
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Consecutive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Subtract the change of reading order from the source vector
and add its unit differences to the translation term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open UniqueCFT.Report (Law)
open Meet.Reading (Hilbert)
open Schedule (lex)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Tier (Slim Glides fixed)
open Real (exp)

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype U] {m k N : ℕ} {K : Channel (width m) A} {κ δ d D e E : ℝ}
    {hc : Meet.Mixing.Interior K} {B : ℕ → ℝ} {r : Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}

def reassignedBound (d D E : ℝ) :=
  max (D+E) (max ((D+E)*exp d*(1-exp (-(d/2)))⁻¹)
    (3*D*exp d*(1-exp (-(d/2)))⁻¹ + E))

theorem reassigned_pos (d : ℝ) (hD : 0 < D) (hE : 0 < E) :
    0 < reassignedBound d D E := (add_pos hD hE).trans_le (le_max_left _ _)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
private theorem subtract_cost {p : Letters A} {U V X Y Z : Hilbert p}
    (hk : 1 ≤ k) (hx : NormLE p k D (X-(U+Z))) (hy : NormLE p k E (Y-(U-V))) :
    NormLE p k (D+E) (X-Y-(V+Z)) := by
  rw [show X-Y-(V+Z) = X-(U+Z)-(Y-(U-V)) by abel]
  exact hx.sub hy hk

theorem reassign (s : Update ν hc κ δ B) (μ : Schedule)
    (hk : 1 ≤ k) (hd : 0 < d) (he : 0 < e)
    (ha : Assigned s r (2*k) d D)
    (hs : Switch s.hh' s.top.entries_pos (2*k) e E
      (fun N => acted s.block r s.top.entries_pos lex N - acted s.block r s.top.entries_pos μ N)) :
    Charged μ r s.hh s.hh' s.base.entries_pos s.top.entries_pos s.push (2*k)
      (min d e / 2) (reassignedBound (min d e) D E)
      (Tier.fixed ν s.p s.P) (Tier.fixed ν s.p' s.O) := by
  obtain ⟨X,Y,hxy,hX,hY,hN⟩ := ha
  obtain ⟨Z,hZ,hZ',hN'⟩ := hs
  let a := min d e
  have h₁ : a ≤ d := min_le_left _ _
  have h₂ : a ≤ e := min_le_right _ _
  have h₃ : 0 < a := lt_min hd he
  have h₄ := half_le_self h₃.le
  have hk' : 1 ≤ 2*k := by omega
  have hx := (hX.mono h₁ le_rfl).add hk' ((hZ.neg hk').mono h₂ le_rfl)
  rw [← sub_eq_add_neg] at hx
  have hy := (hY.mono h₁ le_rfl).shifts hk h₃
  have hb := Couple.Shifts.add (half_pos h₃) hk hy (hZ'.mono le_rfl (h₄.trans h₂) le_rfl)
  refine ⟨X-Z,(hx.decays hk' h₃).mono le_rfl le_rfl ((le_max_left _ _).trans (le_max_right _ _)),
    ?_,fun N hn => ?_⟩
  · rw [show summed s.p' (Tier.fixed ν s.p' s.O) -
      (advance s.hh s.base.entries_pos s.push (summed s.p (Tier.fixed ν s.p s.P)) + (X-Z)) = Y+Z
        by rw [← sub_sub, hxy]; abel]
    exact hb.mono le_rfl le_rfl ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c,hc⟩ := hN N hn
  refine ⟨c,?_⟩
  rw [expand_offset]
  change NormLE s.p' (2*k) _
    (X-Z - (acted s.block r s.top.entries_pos μ N + c • (Hilbert.tests s.p').one))
  have hz := subtract_cost hk' hc (hN' N)
  have hcost {t U : ℝ} (ht : a ≤ t) (hU : 0 ≤ U) :
      U*exp (-(t*N)) ≤ U*exp (-(a/2*N)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (h₄.trans ht) (Nat.cast_nonneg _)))) hU
  have hm : D+E ≤ reassignedBound a D E := le_max_left _ _
  exact hz.mono ((add_le_add (hcost h₁ hX.nonneg) (hcost h₂ hZ.nonneg)).trans
      ((add_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
