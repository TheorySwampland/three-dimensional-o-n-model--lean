module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Gate
import Mathlib.Tactic.Abel

/-! The finite source difference is the column minus the row.
Replacing the column by a translated row costs only the localization error. -/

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

def acted (p : Marginals F) (r : Route A F) (hq : ∀ S x, 0 < entries q S x)
    (μ : Schedule) (N : ℕ) : Hilbert q :=
  (Hilbert.tests q).expand (box N) (routeSource μ 0 (table q hq (box N)) r (p N))

theorem Track.acted_eq (t : Track A r K b G) (p : Marginals F)
    (hq : ∀ S x, 0 < entries q S x) (μ : Schedule) (N : ℕ) :
    acted p r hq μ N = predictor (tape (p N) K) (b ∘ Prod.snd) hq (changeAt G μ (p N) 0) :=
  congrArg ((Hilbert.tests q).expand _) (funext fun y => (t.conditioned μ 0 _ _ y).symm)

theorem Track.price_row (t : Track A r K b G) (h : Display p K b hq c C)
    (μ ρ : Schedule) (N : ℕ) :
    acted p r hq μ N = ∑ v ∈ box N, price p K b hq G μ ρ N 0 v := by
  rw [t.acted_eq]
  simp only [price,← (h.send N).prediction_sum,tile,
    μ.row ρ (show (0:Site) ∈ box N from Critical.mem_box_norm.mpr (by simp))]
  rfl

theorem Track.price_column (t : Track A r K b G) (h : Display p K b hq c C)
    (μ ρ : Schedule) (N : ℕ) :
    acted p r hq ρ N = ∑ v ∈ box N, price p K b hq G μ ρ N (-v) 0 := by
  have hh := t.price_row h ρ μ N
  rw [hh]
  refine sum_bij' (fun v _ => -v) (fun v _ => -v)
    (fun _ hv => neg_inside hv) (fun _ hv => neg_inside hv)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) fun v hv => ?_
  rw [neg_neg]
  exact congrArg (predictor (tape (p N) K) (b ∘ Prod.snd) hq)
    (funext fun x => ρ.cross_comm μ (Critical.mem_box_norm.mpr (by simp)) hv (G (box N) (p N) x _))

variable {E : ℝ}

theorem Track.order_cost (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C) (hh : Homogeneous q)
    (hk : 0 < k) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hM : 0 < M) (hb : ∀ j ≤ N+1, ∀ x W S, |G (box j) (p j) x W S| ≤ M)
    (hE : Covers k N M d D c C E) (μ ρ : Schedule) :
    NormLE q k ((box N).card*E) (acted p r hq ρ N - acted p r hq μ N -
      displacement hh N (price p K b hq G μ ρ N 0)) := by
  rw [t.price_row h μ ρ,t.price_column h μ ρ,displacement,← sum_sub_distrib,← sum_sub_distrib]
  have ha := NormLE.sum (box N) hk
    (fun v hv => t.correspond he h hh hk hD hc hC hM hb hE hv μ ρ)
  simpa only [sub_sub_sub_cancel_right] using ha

theorem Track.order_step (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C) (hh : Homogeneous q)
    (hk : 0 < k) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hM : 0 < M) (hb : ∀ j ≤ N+1, ∀ x W S, |G (box j) (p j) x W S| ≤ M)
    (hE : Covers k N M d D c C E) (μ ρ : Schedule) (hk₂ : 2 ≤ k) :
    ∀ a : ℝ, 0 < a → ∃ B : ↥(box 1) → Hilbert q,
      (∀ u, Tier.Slim hq k a (pathCost a (N+1) E) (B u)) ∧
      displacement hh (N+1) (price p K b hq G μ ρ (N+1) 0) -
        displacement hh N (price p K b hq G μ ρ N 0) = flow hh B := by
  intro a ha
  let R := fun j => price p K b hq G μ ρ j 0
  let X := fun v => R (N+1) v - gated N v (R N v)
  have hf (v : Site) : FixedOn hq (N+1) (X v) := by
    refine (prediction_fixed _ _ _ _).sub ?_
    exact fun j hj => fixed_gated N v (prediction_fixed _ _ _ _) j (by omega)
  obtain ⟨B,hB,hx⟩ := displace hh hk₂ ha (R := X) (fun v hv =>
    ⟨hf v,t.successive he h hh hk hD hc hC hM hb hE hv μ ρ⟩)
  refine ⟨B,hB,?_⟩
  have h₁ : displacement hh N (R N) = displacement hh (N+1) (fun v => gated N v (R N v)) := by
    unfold displacement
    refine sum_congr rfl (g := fun v => translate hh (-v) (gated N v (R N v)) - gated N v (R N v))
      (fun v hv => by simp [gated,hv]) |>.trans ?_
    exact sum_subset (box_subset (Nat.le_succ N)) fun v _ hv => by simp [gated,hv]
  change displacement hh (N+1) (R (N+1)) - displacement hh N (R N) = _
  rw [h₁,← hx]
  simp only [displacement,X,map_sub,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sub_sub_sub_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
