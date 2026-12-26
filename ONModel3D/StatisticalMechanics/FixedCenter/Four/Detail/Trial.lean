module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Power
import Mathlib.Tactic

/-! The three uses of the prediction estimate in center/sensitive.md
at the scales for the second starting rule of center/sequence.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Record
open Domination (block)

variable {N : ℕ+} {k : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {S : Set (Spin N → ℝ)} {C r δ p b m n l : ℝ} {A : Type} [TopologicalSpace A] [CompactSpace A]
  [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {ρ : Measure A}
  [IsProbabilityMeasure ρ] {s : A → ℝ} {F G : Spin N → ℝ} {R : ℕ} {ι : Type} [Fintype ι]
  [DecidableEq ι] {f : ι → A → (DyadicTorus k → Spin N) → ℝ}

local notation "T" => DyadicTorus k
local notation "Ω" => (DyadicTorus k → Spin N)
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

variable {u α e D : ℝ}

/-- Fixed information and low-frequency estimates for all probes in this trial. -/
structure Trial (ν : Measure Ω) (ρ : Measure A) (S : Set (Spin N → ℝ)) (F : Spin N → ℝ)
    (s : A → ℝ) (C D δ e u α : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  range : α ∈ Set.Icc (1.72:ℝ) 2
  regular : Group.Controls ν S F C (u ^ (16:ℝ)) (u ^ α)
  cpos : 0 < C
  dpos : 0 ≤ D
  nonneg : 0 ≤ δ
  tiny : δ ≤ u ^ (16:ℝ)
  fair : Fair ρ s
  start : 0.495 ≤ e
  stop : e < 1/2
  uniform : Level ν ρ (insert F S) bottom toll δ (u ^ (16:ℝ)) e D

def specialCost (C D : ℝ) := cost C (5*D) (5*D) (6*C)

def ordinaryCost (C D : ℝ) := cost C (5*D) (specialCost C D) (3872*C + 2)

def finalCost (C D : ℝ) := cost C (ordinaryCost C D) (5*D) (6*C)

theorem specialCost_nonneg (hc : 0 < C) (hd : 0 ≤ D) : 0 ≤ specialCost C D :=
  cost_nonneg hc (by positivity) (by positivity) (by positivity)

theorem ordinaryCost_nonneg (hc : 0 < C) (hd : 0 ≤ D) : 0 ≤ ordinaryCost C D :=
  cost_nonneg hc (by positivity) (specialCost_nonneg hc hd) (by positivity)

theorem finalCost_nonneg (hc : 0 < C) (hd : 0 ≤ D) : 0 ≤ finalCost C D :=
  cost_nonneg hc (ordinaryCost_nonneg hc hd) (by positivity) (by positivity)

variable (t : Trial ν ρ S F s C D δ e u α)

include t

/-- The preliminary harmonic estimate after adding both new probes. -/
theorem Trial.special (a₂ : Scale u 3.1 k) (h : Pair ν ρ S F f δ p b)
    (hp : 0 < p) (hp' : p ≤ 2 * u ^ (10.3:ℝ)) (hd : δ ≤ p)
    (hb : 0 ≤ b) (hb' : b ≤ u ^ (9.3:ℝ)) :
    gain ν ρ f F ≤ V * (specialCost C D * u ^ (6.16:ℝ)) := by
  have hu := t.pos
  have hD := t.dpos
  have hC := t.cpos
  have hν := t.regular.regular
  have hF : F ∈ insert F S := Set.mem_insert _ _
  have h' := h.add_special t.fair t.nonneg (hν.continuous F hF)
    (strength_bound hν hF a₂.i)
  have hl : strength a₂.i ^ 2 ≤ u ^ (6.2:ℝ) := by
    simpa only [show (2:ℝ) * 3.1 = 6.2 by norm_num] using a₂.strength_le hu
  have hx : p + (b + strength a₂.i ^ 2) ≤ 4 * u ^ (6.2:ℝ) := by
    have h1 := decrease hu t.small (by norm_num : (6.2:ℝ) ≤ 10.3)
    have h2 := decrease hu t.small (by norm_num : (6.2:ℝ) ≤ 9.3)
    linarith only [h1, h2, hp', hb', hl]
  have hv : δ ≤ 2 * (p + (b + strength a₂.i ^ 2)) := by
    linarith only [hd, hp, hb, sq_nonneg (strength a₂.i)]
  have h3 : u ^ (16:ℝ) ≤ u ^ (3.06:ℝ) := decrease hu t.small (by norm_num)
  have hc {H : Spin N → ℝ} (hh : H ∈ insert F S) := h'.coarse t.uniform hu t.small hD
    t.start t.stop (by positivity) hv hx (by norm_num) (by norm_num : (3.06:ℝ) ≤ 6.2 * 0.495) h3 hh
  exact h.power hν hC t.fair hF a₂ hu t.small
    (a₂.special hu t.small t.regular hC
      (by linarith only [t.range.1] : (6.16:ℝ) ≤ 2*α + 3.1) (by norm_num))
    (by positivity : 0 ≤ 5 * D) (by positivity : 0 ≤ 5 * D) t.nonneg
    (t.tiny.trans h3) (t.tiny.trans h3) hp.le hp' hb
    (hb'.trans (le_mul_of_one_le_left (by positivity) one_le_two)) (by norm_num) (by norm_num)
    (fun _ hh => hc (Set.mem_insert_of_mem _ hh)) (hc hF)

omit [IsProbabilityMeasure ν] [CompactSpace A] [T2Space A] [BorelSpace A]
    [SecondCountableTopology A] [IsProbabilityMeasure ρ] in
private theorem Trial.preliminary (h : Pair ν ρ S F f δ p b)
    (hp : 0 < p) (hp' : p ≤ 2 * u ^ (10.3:ℝ)) (hd : δ ≤ p)
    (hb : 0 ≤ b) (hb' : b ≤ u ^ (9.3:ℝ)) (hG : G ∈ insert F S) :
    gain ν ρ f G ≤ V * (5*D * u ^ (4.6:ℝ)) := by
  have hx : p+b ≤ 4 * u ^ (9.3:ℝ) := by
    linarith only [hp, hp', hb', decrease t.pos t.small (by norm_num : (9.3:ℝ) ≤ 10.3)]
  exact h.coarse t.uniform t.pos t.small t.dpos t.start t.stop (by positivity)
    (by linarith only [hb, hp, hd]) hx (by norm_num) (by norm_num)
    (decrease t.pos t.small (by norm_num)) hG

/-- The ordinary readings use the sharper estimate for the old harmonic probe. -/
theorem Trial.ordinary (a₁ : Scale u 5.15 k) (a₂ : Scale u 3.1 k)
    (h : Pair ν ρ S F f δ p b) (hp : 0 < p) (hp' : p ≤ u ^ (12.24:ℝ)) (hd : δ ≤ p)
    (hb : 0 ≤ b) (hb' : b ≤ u ^ (9.3:ℝ)) (hG : G ∈ S) :
    gain ν ρ f G ≤ V * (ordinaryCost C D * u ^ (5.15:ℝ)) := by
  have hu := t.pos
  have hD := t.dpos
  have hC := t.cpos
  have hν := t.regular.regular
  have hG' : G ∈ insert F S := Set.mem_insert_of_mem _ hG
  have h' := h.add_ordinary t.fair t.nonneg (hν.continuous G hG') hG
    (strength_bound hν hG' a₁.i)
  have hl : strength a₁.i ^ 2 ≤ u ^ (10.3:ℝ) := by
    simpa only [show (2:ℝ) * 5.15 = 10.3 by norm_num] using a₁.strength_le hu
  have hx : p + strength a₁.i ^ 2 ≤ 2 * u ^ (10.3:ℝ) := by
    linarith only [hp', hl, decrease hu t.small (by norm_num : (10.3:ℝ) ≤ 12.24)]
  have hv : δ ≤ p + strength a₁.i ^ 2 := hd.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hp0 : 0 < p + strength a₁.i ^ 2 := by positivity
  have hd1 := t.tiny.trans (decrease hu t.small (by norm_num : (4.6:ℝ) ≤ 16))
  have hd2 := t.tiny.trans (decrease hu t.small (by norm_num : (6.16:ℝ) ≤ 16))
  exact h.power hν hC t.fair hG' a₁ hu t.small
    (a₁.ordinary hν hC hG' (decrease hu t.small (by norm_num)))
    (by positivity : 0 ≤ 5 * D) (specialCost_nonneg hC hD) t.nonneg hd1 hd2 hp.le
    (hp'.trans (le_mul_of_one_le_left (by positivity) one_le_two)) hb
    (hb'.trans (le_mul_of_one_le_left (by positivity) one_le_two)) (by norm_num) (by norm_num)
    (fun _ hh => t.preliminary h' hp0 hx hv hb hb' (Set.mem_insert_of_mem _ hh))
    (t.special a₂ h' hp0 hx hv hb hb')

/-- The probe of the second harmonic has been added after the original record.
All of the old observations are ordinary, so the first step charges only
the ordinary estimate. -/
theorem Trial.final (a₀ : Scale u 4.65 k) (a₁ : Scale u 5.15 k) (a₂ : Scale u 3.1 k)
    (h : Pair ν ρ S F f δ (u ^ (8.8 + 2*α)) 0) :
    gain ν ρ f F ≤ V * (finalCost C D * u ^ (4.65 + 2*α)) := by
  have hu := t.pos
  have hD := t.dpos
  have hC := t.cpos
  have hν := t.regular.regular
  have hF : F ∈ insert F S := Set.mem_insert _ _
  have h' := h.add_special t.fair t.nonneg (hν.continuous F hF)
    (strength_bound hν hF a₀.i)
  have hl : 0 + strength a₀.i ^ 2 ≤ u ^ (9.3:ℝ) := by
    simpa only [zero_add, show (2:ℝ) * 4.65 = 9.3 by norm_num] using a₀.strength_le hu
  have hp := Real.rpow_pos_of_pos hu (8.8+2*α)
  have hp' := decrease hu t.small (show 12.24 ≤ 8.8 + 2*α by linarith only [t.range.1])
  have hd := t.tiny.trans
    (decrease hu t.small (show 8.8 + 2*α ≤ 16 by linarith only [t.range.2]))
  have hp2 := hp'.trans (decrease hu t.small (by norm_num : (10.3:ℝ) ≤ 12.24))
  have hb : 0 ≤ 0 + strength a₀.i ^ 2 := by positivity
  have hd1 := t.tiny.trans (decrease hu t.small (by norm_num : (5.15:ℝ) ≤ 16))
  have hd2 := t.tiny.trans (decrease hu t.small (by norm_num : (4.6:ℝ) ≤ 16))
  exact h.power hν hC t.fair hF a₀ hu t.small
    (a₀.special hu t.small t.regular hC
      (by linarith only : 4.65 + 2*α ≤ 2*α + 4.65)
      (by linarith only [t.range.2]))
    (ordinaryCost_nonneg hC hD) (by positivity : 0 ≤ 5 * D) t.nonneg hd1 hd2 hp.le
    (le_mul_of_one_le_left hp.le one_le_two) le_rfl
    (by positivity : (0:ℝ) ≤ 2 * u ^ (16:ℝ)) (by linarith only)
    (by linarith only [t.range.2])
    (fun _ hh => t.ordinary a₁ a₂ h' hp hp' hd hb hl hh)
    (t.preliminary h' hp (hp2.trans (le_mul_of_one_le_left (by positivity) one_le_two))
      hd hb hl hF)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
