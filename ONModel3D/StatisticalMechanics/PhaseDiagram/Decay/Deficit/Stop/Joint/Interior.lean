module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Outcome

/-! The remaining estimates concern the stopped law only. The thresholds are predictable,
and their moment inequalities may use the same provisional constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder
open QuantumFieldTheory.SpinField.Critical (RealTest)
open Schatten (clock live)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {φ : RealTest} {β A κ b b₁ b₂ c c₁ τ s C δ d D γ C₁ : ℝ} {n p R K m : ℕ}
  {P : Protocol ↥(slab s (thickness n) R) K} {I : Type}
  {𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I}

/-- All the moment bounds at the common stopping time. -/
def Closed (T : Schatten.Tree (Record K)) (t : Record K → ℕ)
    (inner : ℕ → Record K → Prop) (q : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (W : Threshold ι K) (ε : ℝ), ε < 1 ∧ W.cost ε ≤ q ∧
    (∀ ξ, ¬ inner (t ξ) ξ → ∃ i, W.level i ≤ W.X i ξ) ∧ W.Improves T ε

/-- At a fixed protocol and with given initial and segment tests, the work left in the
stopped law consists of the interior thresholds and the normalized column estimate. -/
def Interior (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I)
    (hq : Signal (signal i j (slab s (thickness n) R))) (m p : ℕ) (b c δ D C τ : ℝ) : Prop :=
  let q := signal i j (slab s (thickness n) R)
  let Q := scaled i j ν R (slab s (thickness n) R)
  let μ := ν.toMeasure
  let L := firstOrder κ n
  let J := lastOrder A R
  let H := fun x : ↥(slab s (thickness n) R) => (x.val 0).toNat
  let v := pairRadius κ n
  let hreg := hq.regular μ
  ∀ g, ∀ h : Keeping P q 𝒯.pass g, (P.total q μ fun ξ σ => 1 - g K ξ σ) ≤ tiny κ b n →
    Warm (h.walk hreg) Q P.site H m J L R A v δ
      (startGain L (thickness n) c v) (Mark.label s (thickness n)) →
    ∃ inner : ℕ → Record K → Prop, (∀ k, Known k (inner k)) ∧
      (∀ k < K, ∀ ξ, inner k ξ → Current P k (center P q μ (g K) k ξ) Q δ) ∧
      let act := allow P q μ (g K) (reserve κ b n) inner (Fence 𝒯 h hreg D v)
      ∀ u : Guard P q μ (g K) (reserve κ b n) act,
        Closed (u.system h hreg).chance.tree (u.system h hreg).time inner (fee n) ∧
        StableColumn (u.system h hreg) act Q P.site H m J L R A (radius κ n) (C * τ + error n p)

/-- The bounds at all observation scales, with the number of reports chosen last. The
first coordinate exponent and the radius of the columns are fixed as in positive/single.md. -/
def Uniform (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ c > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ c ∧ δ ≤ 1/16 ∧ ∃ A₀ : ℝ, ∀ A ≥ A₀,
    ∃ κ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ b > (0:ℝ), ∀ γ > (0:ℝ),
    ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ c₁ C₁ d D : ℝ, 0 < c₁ → ∀ p : ℕ,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Late i j ν η C₀ fun R =>
      ∃ m₀ : ℕ, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (K m : ℕ)
        (P : Protocol ↥(slab s (thickness n) R) K)
        (step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K), m₀ ≤ m →
        Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁ →
        ∀ (I : Type) [Fintype I] (𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I)
          (e : ℝ), Cover 𝒯 d e → ∀ hq, Interior 𝒯 hq m p b c δ D C τ

/-- Assemble the stopping rule and transfer both columns for the actual protocol. -/
theorem Interior.outcome [Fintype I] (h : Setting β ν i j) (hφ : IsWindow φ)
    (hR : 0 < R) (hκ : 0 < κ) (hδ : 0 < δ) (hδc : δ ≤ c) (hδ' : δ ≤ 1/16)
    (hA : 4 + 402/δ ≤ A) (hr : Room N A κ b b₁ b₂ c c₁ p n)
    (hJ : firstOrder κ n ≤ lastOrder A R)
    (hs : Seed i j ν s (thickness n) A c R (firstOrder κ n) (lastOrder A R)
      (tiny κ b₂ n) (tiny κ b n))
    (ht : Cover 𝒯 d (tiny κ b₁ n)) (hp : Pieces 𝒯 D (tiny κ b n) (fee n))
    (hg : ∀ k ξ, P.gain k ξ ≤ 1/4)
    {hq : Signal (signal i j (slab s (thickness n) R))}
    (hu : Interior 𝒯 hq m p b c δ D C τ) :
    Outcome i j ν φ s n p R m P c₁ (16 * n^2 * C) τ := by
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 4) hr.four
  have hN : 2 ≤ N.val := by have := h.lower; omega
  have hv := pair_pos κ hn
  have hv1 := pair_le hκ hn
  have hvr := fun (r : ℕ) (hl : firstOrder κ n ≤ r) (_ : r ≤ lastOrder A R) => hr.floor r hl
  obtain ⟨g,hg',hb,hcost,hw⟩ := hs.opening ht h hφ hR (Nat.cast_pos.mpr hn) hr.pay hq hδ hδc hδ'
    (thickness_pos hn).le hv hr.ratio hvr m
  obtain ⟨inner,hi,hl,hc⟩ := hu g hg' hcost hw
  let hreg := hq.regular ν.toMeasure
  have h₁ := keep_total_add hg' hreg
  have hπ : 7/8 ≤ P.total (signal i j _) ν.toMeasure (g K) := by linarith [hr.prior]
  have hu' := guard hi (known_fence 𝒯 hg' hreg D (pairRadius κ n)) hg hπ (reserve_pos κ b n)
  obtain ⟨⟨ι,hi',W,ε,hε,hprice,hreach,himp⟩,hcol⟩ := hc hu'
  have hstop := joint_fence hp hN h.ne hR hδ (by linarith) hA hr.low hr.first hg' hreg hcost
    hvr hv1 hi hl hu' W hreach hε himp
  exact Joint.outcome hN h.ne hφ hR hκ hr hJ hg' hreg hb hcost hu'
    (hstop.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprice zero_le_two))) hcol

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
