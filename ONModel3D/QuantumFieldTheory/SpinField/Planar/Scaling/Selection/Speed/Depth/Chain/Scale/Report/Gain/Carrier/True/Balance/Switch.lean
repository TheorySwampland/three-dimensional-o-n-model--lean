module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Sum
import Mathlib.Tactic.Positivity

/-! Changing the disclosure order changes the limiting predicted
source by a sum of local unit translation differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Critical.Cut (box_subset)
open Real (exp)
open Meet.Reading (Hilbert project)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (grouped)
open NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {m n N s k : ℕ} {u v z : Site} {ν : ProbabilityMeasure Ω}
    {κ δ d D c C M : ℝ} {p : Marginals F} {K : F → Law U} {b : U → A}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}

variable [Nonempty A] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {r : Route A F} {G : Book F U}

open Tier (Slim)

def Switch (hh : Homogeneous q) (hq : ∀ S x, 0 < entries q S x)
    (k : ℕ) (d D : ℝ) (V : ℕ → Hilbert q) : Prop :=
  ∃ X, Slim hq k d D X ∧ Couple.Shifts hh k d D X ∧
    ∀ N : ℕ, NormLE q k (D*exp (-(d*N))) (X - V N)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem displacement_zero (hh : Homogeneous q) (R : Site → Hilbert q) :
    displacement hh 0 R = 0 := by
  refine sum_eq_zero fun v hv => ?_
  have he : v = 0 := norm_le_zero_iff.mp (by simpa using Critical.mem_box_norm.mp hv)
  rw [he,neg_zero,Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply,sub_self]

theorem Track.switch (t : Track A r K b G)
    (hk : 1 ≤ k) (hd : 0 < d) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 < M) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ),
    ∀ {p : Marginals F} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
      (hh : Homogeneous q), Display p K b hq c C → (∀ j, LocalEntries G (p j) K d D) →
      (∀ N : ℕ, ∀ j ≤ N+1, ∀ x W S, |G (box j) (p j) x W S| ≤ M*(1+(N:ℝ))^3) →
      ∀ μ ρ : Schedule, Switch hh hq (2*k) a B (fun N => acted p r hq ρ N - acted p r hq μ N) := by
  have hk' : 2 ≤ 2*k := by omega
  have hk₀ : 0 < 2*k := by omega
  obtain ⟨e,he,T,hT,hcost⟩ := rates hk₀ hM hd hD hc hC
  obtain ⟨a,ha,R,hR,hr⟩ := path_rate he hT
  let S := seriesCost a R
  have hS : 0 ≤ S := seriesCost_nonneg ha hR.le
  let E := Fintype.card ↥(box 1) * (2*S) + R
  have hE : 0 < E := by unfold E; positivity
  let B := max E (max (flowCost a S) (S*exp a*(1-exp (-(a/2)))⁻¹))
  have heB : E ≤ B := le_max_left _ _
  refine ⟨a/2,half_pos ha,B,hE.trans_le heB,?_⟩

  intro p q hq hh h hy hb μ ρ
  let X := fun N => displacement hh N (price p K b hq G μ ρ N 0)
  have hx (N : ℕ) : ∃ B : ↥(box 1) → Hilbert q,
      (∀ u, Slim hq (2*k) a (R*exp (-(a*N))) (B u)) ∧ X (N+1)-X N = flow hh B := by
    obtain ⟨B,hB,ht⟩ := t.order_step hy h hh hk₀ hD hc hC
      (by positivity) (hb N) (hcost N) μ ρ hk' a ha
    exact ⟨B,fun u => (hB u).mono le_rfl (hr N).1,ht⟩
  obtain ⟨Z,hZ,hx'⟩ := accumulate hh hk' ha hR.le (X := X) (displacement_zero hh _) hx
  have hf := flow_slim hh hk' ha hZ
  have ht := shifts_flow hk ha hZ hh
  refine ⟨flow hh Z,hf.mono (half_le_self ha.le) ((le_max_left _ _).trans (le_max_right _ _)),
    ht.mono le_rfl le_rfl ((le_max_right _ _).trans (le_max_right _ _)),fun N => ?_⟩
  have hn := t.order_cost hy h hh hk₀ hD hc hC (by positivity) (hb N) (hcost N) μ ρ
  have hm := (hx' N).chain ((hn.mono (hr N).2).reverse) hk₀
  refine hm.mono ?_
  rw [← add_mul]
  exact mul_le_mul heB (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (half_le_self ha.le) (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (hE.le.trans heB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
