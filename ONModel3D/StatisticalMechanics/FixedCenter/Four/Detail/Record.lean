module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Group.Regular
import Mathlib.Tactic

/-! Two classes of probes as in center/sensitive.md. The cost of adding
ordinary observations is separated from that of the distinguished signal.
This lets a later prediction use a sharper second moment for that signal. -/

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

/-- The sum of one-site squared prediction errors. -/
def gain (ν : Measure Ω) (ρ : Measure A) (f : ι → A → Ω → ℝ) (G : Spin N → ℝ) : ℝ :=
  ∑ x, gap ν ρ f Finset.univ (fun ω => G (ω x)) (∫ ω, G (ω x) ∂ν)

/-- Upper bound on the chain of pre-existing observations, tested against
the entire record with one new probe. -/
def expense (ν : Measure Ω) (ρ : Measure A) (f : ι → A → Ω → ℝ)
    {κ : Type} [Fintype κ] (g : κ → A → Ω → ℝ) : ℝ :=
  ∑ i, ∫ a, gap ν ρ g Finset.univ (f i a) (single ν f i a) ∂ρ

/-- A sparse record with separate strengths for the ordinary family and
one distinguished probe. -/
structure Pair (ν : Measure Ω) (ρ : Measure A) (S : Set (Spin N → ℝ)) (F : Spin N → ℝ)
    (f : ι → A → Ω → ℝ) (δ p b : ℝ) : Prop where
  kernel : Kernel ρ f
  floor : ∀ i a ω, bottom ≤ f i a ω
  bound : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (g : κ → A → Ω → ℝ)
      (m n : ℝ), 0 ≤ m → 0 ≤ n → Kernel ρ g →
      (∀ G ∈ S, gain ν ρ g G ≤ V * m) → gain ν ρ g F ≤ V * n →
      expense ν ρ f g ≤ toll * (V * (p * (m + δ) + b * (n + δ)))

omit [DecidableEq ι] [IsProbabilityMeasure ν] [CompactSpace A] [T2Space A]
  [BorelSpace A] [SecondCountableTopology A] [IsProbabilityMeasure ρ] in
theorem ordinary (hf : Kernel ρ f) (hl : ∀ i a ω, bottom ≤ f i a ω)
    (hp : Sparse ν ρ S f toll δ p) (F : Spin N → ℝ) : Pair ν ρ S F f δ p 0 := by
  refine ⟨hf, hl, ?_⟩
  intro κ _ _ g m n hm _ hg hb _
  exact (hp κ g m hm hg hb).trans_eq (by ring)

omit [DecidableEq ι] [IsProbabilityMeasure ν] [CompactSpace A] [T2Space A]
  [BorelSpace A] [SecondCountableTopology A] [IsProbabilityMeasure ρ] in
theorem Pair.sparse (h : Pair ν ρ S F f δ p b) :
    Sparse ν ρ (insert F S) f toll δ (p+b) := by
  intro κ _ _ g m hm hg hb
  exact (h.bound κ g m m hm hm hg (fun G hG => hb G (Set.mem_insert_of_mem _ hG))
    (hb F (Set.mem_insert _ _))).trans_eq (by ring)

omit [DecidableEq ι] [T2Space A] [SecondCountableTopology A] in
theorem Pair.add_ordinary (h : Pair ν ρ S F f δ p b) (hs : Fair ρ s)
    (hδ : 0 ≤ δ) (hc : Continuous G) (hG : G ∈ S) (hl : ∀ t, |l * G t| ≤ 1 / 2) :
    Pair ν ρ S F (Sum.elim f (probe s l G)) δ (p + l^2) b := by
  refine ⟨h.kernel.sum (kernel_probe hs hc hl), ?_, ?_⟩
  · rintro (i|x) a ω
    exacts [h.floor i a ω, bottom_le.trans (probe_ge hs hl x a ω)]
  intro κ _ _ g m n hm hn hg hb hn'
  have hv := sparse_probe (ν := ν) hs hc hG l one_le_toll hδ κ g m hm hg hb
  have hu := h.bound κ g m n hm hn hg hb hn'
  rw [expense, Fintype.sum_sum_type]
  exact (add_le_add hu hv).trans_eq (by ring)

omit [DecidableEq ι] [T2Space A] [SecondCountableTopology A] in
theorem Pair.add_special (h : Pair ν ρ S F f δ p b) (hs : Fair ρ s)
    (hδ : 0 ≤ δ) (hc : Continuous F) (hl : ∀ t, |l * F t| ≤ 1 / 2) :
    Pair ν ρ S F (Sum.elim f (probe s l F)) δ p (b + l^2) := by
  refine ⟨h.kernel.sum (kernel_probe hs hc hl), ?_, ?_⟩
  · rintro (i|x) a ω
    exacts [h.floor i a ω, bottom_le.trans (probe_ge hs hl x a ω)]
  intro κ _ _ g m n hm hn hg hb hn'
  have hv := sparse_probe (ν := ν) hs hc (Set.mem_singleton F) l one_le_toll hδ κ g n hn hg
    (by rintro H (rfl : H = F); exact hn')
  have hu := h.bound κ g m n hm hn hg hb hn'
  rw [expense, Fintype.sum_sum_type]
  exact (add_le_add hu hv).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
