module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Rates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend a row by zero beyond the observed region. The successive
increments remain exponentially small at every site, including the outer edge. -/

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

variable {E : ℝ} {μ ρ : Schedule}

def gated (N : ℕ) (v : Site) (X : Hilbert q) : Hilbert q := if v ∈ box N then X else 0

omit [Nonempty A] in
theorem fixed_gated (N : ℕ) (v : Site) {X : Hilbert q} (hx : FixedOn hq N X) :
    FixedOn hq N (gated N v X) := by
  unfold gated
  split
  · exact hx
  exact fun _ _ => map_zero _

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem norm_gated (hM : 0 ≤ M) (N : ℕ) (v : Site) {X : Hilbert q}
    (hx : v ∈ box N → NormLE q k M X) : NormLE q k M (gated N v X) := by
  unfold gated
  split
  · exact hx ‹_›
  exact (NormLE.zero q k).mono hM

omit [Nonempty A] [Nonempty F] [Nonempty U] [MeasurableSpace F] [MeasurableSingletonClass F]
  [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem price_norm (h : Display p K b hq c C) (hk : 0 < k)
    (hu : u ∈ box N) (hv : v ∈ box N) (hM : 0 ≤ M)
    (hb : ∀ x W S, |G (box N) (p N) x W S| ≤ M) (μ ρ : Schedule) :
    NormLE q k (4*M) (price p K b hq G μ ρ N u v) :=
  (h.send N).prediction hk (Moment.uniform _ _ (by positivity) fun x =>
    μ.cross_bound ρ hu hv (hb x (box N)))

theorem Track.successive (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C) (hh : Homogeneous q)
    (hk : 0 < k) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hM : 0 < M) (hb : ∀ j ≤ N+1, ∀ x W S, |G (box j) (p j) x W S| ≤ M)
    (hE : Covers k N M d D c C E) (hv : v ∈ box (N+1)) (μ ρ : Schedule) :
    NormLE q k E (price p K b hq G μ ρ (N+1) 0 v - gated N v (price p K b hq G μ ρ N 0 v)) := by
  have h₀ (j) : (0:Site) ∈ box j := Critical.mem_box_norm.mpr (by simp)
  by_cases hx : N < 1024
  · have ha := price_norm h hk (h₀ _) hv hM.le (hb _ le_rfl) μ ρ
    have hy := norm_gated (by positivity : 0 ≤ 4*M) N v
      (fun hv' => price_norm h hk (h₀ _) hv' hM.le (hb _ (by omega)) μ ρ)
    exact (ha.sub hy hk).mono ((show 4*M+4*M = 8*M by ring).trans_le (hE.1 hx))
  let s := N/64
  have hs : 16 ≤ s := by unfold s; omega
  have hn : 64*s ≤ N := by unfold s; omega
  have hN : N+1 ≤ 128*s := by unfold s; omega
  obtain ⟨ha,ht⟩ := hE.2 s hn hN
  by_cases hnear : v ∈ box (2*s)
  · have hv' : v ∈ box N := box_subset (by omega) hnear
    rw [gated,ite_eq_left hv']
    have hy := t.stay he h hh hk hD hc hC hs (by omega) (Nat.le_succ N) hN hnear hM hb μ ρ
    exact hy.mono ((le_mul_of_one_le_left (lpNorm_nonneg.trans hy.2) one_le_two).trans ha)
  have h₁ := (t.distant he h hk hD hs (by omega) hN hv hnear hM.le (hb _ le_rfl) μ ρ).2
  have h₂ := norm_gated (tileError_nonneg k s hM.le d hD) N v (fun hv' =>
    (t.distant he h hk hD hs (by omega) (by omega) hv' hnear hM.le (hb _ (by omega)) μ ρ).2)
  rw [two_mul] at ht
  exact (h₁.sub h₂ hk).mono ht

theorem Track.correspond (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C) (hh : Homogeneous q)
    (hk : 0 < k) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hM : 0 < M) (hb : ∀ j ≤ N+1, ∀ x W S, |G (box j) (p j) x W S| ≤ M)
    (hE : Covers k N M d D c C E) (hv : v ∈ box N) (μ ρ : Schedule) :
    NormLE q k E (price p K b hq G μ ρ N (-v) 0 -
      translate hh (-v) (price p K b hq G μ ρ N 0 v)) := by
  have h₀ : (0:Site) ∈ box N := Critical.mem_box_norm.mpr (by simp)
  by_cases hx : N < 1024
  · have ha := price_norm h hk (neg_inside hv) h₀ hM.le (hb _ (by omega)) μ ρ
    have hy := price_norm h hk h₀ hv hM.le (hb _ (by omega)) μ ρ
    exact (ha.sub (hy.shift hh (-v)) hk).mono ((show 4*M+4*M = 8*M by ring).trans_le (hE.1 hx))
  let s := N/64
  have hs : 16 ≤ s := by unfold s; omega
  have hn : 64*s ≤ N := by unfold s; omega
  have hN : N+1 ≤ 128*s := by unfold s; omega
  obtain ⟨ha,ht⟩ := hE.2 s hn hN
  by_cases hnear : v ∈ box (2*s)
  · exact (t.adjacent he h hh hk hD hc hC hs hn (by omega) hnear hM
      (fun j hj => hb _ (by omega)) μ ρ).mono ha
  have hf : -v ∉ box (2*s) := fun e => hnear (by simpa only [neg_neg] using neg_inside e)
  have h₁ := (t.distant he h hk hD hs (by omega) (by omega) (neg_inside hv) hf hM.le (hb _ (by omega)) μ ρ).1
  have h₂ := (t.distant he h hk hD hs (by omega) (by omega) hv hnear hM.le (hb _ (by omega)) μ ρ).2
  rw [two_mul] at ht
  exact (h₁.sub (h₂.shift hh (-v)) hk).mono ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
