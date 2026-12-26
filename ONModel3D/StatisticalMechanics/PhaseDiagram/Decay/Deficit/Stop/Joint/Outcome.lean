module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Reading

/-! The normalized stability estimate on the stopped law gives precisely the two
unnormalized columns and the common stopping rule of `ColumnChange`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder Endpoint
open QuantumFieldTheory.SpinField.Critical (RealTest)
open Schatten (live halted)
open scoped Classical

/-- The change of a single column on the stopped law. -/
def StableColumn {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} {K : ℕ} {T : Walk μ K} (S : Low.Stop T) (act : ℕ → Record K → Prop)
    (Q : V → Ω → ℝ) (site : Fin K → V) (H : V → ℕ) (m J L R : ℕ) (A u a : ℝ) : Prop :=
  ∀ f : Ω → ℝ, Walk.Tame μ f → (∀ ω, |f ω| ≤ 1) →
    S.chance.tree.mean (variation (Report.final (J := J)) (coef site m A L R H u)
      Report.table act (T.single Q f)) ≤ a

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {φ : RealTest} {A κ b b₁ b₂ c c₁ τ s C : ℝ} {n p R K m : ℕ}
  {P : Protocol ↥(slab s (thickness n) R) K}
  {I : Type} {pass : I → Record K → SpinConfiguration N → ℝ}
  {g : ℕ → Record K → SpinConfiguration N → ℝ} {act : ℕ → Record K → Prop}

/-- The two-column conclusion at a record. -/
def Outcome (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (φ : RealTest)
    (s : ℝ) (n p R m : ℕ) {K : ℕ} (P : Protocol ↥(slab s (thickness n) R) K)
    (c₁ C τ : ℝ) : Prop :=
  ∃ (G : Record K → SpinConfiguration N → ℝ) (act : ℕ → Record K → Prop),
    (∀ ξ σ, G ξ σ = 0 ∨ G ξ σ = 1) ∧ (∀ ξ, Measurable (G ξ)) ∧
    (∀ k, Known k (act k)) ∧
    (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - G ξ σ) ≤ (n:ℝ)^(-(p:ℝ)) ∧
    (∀ b ξ σ, G ξ σ = 1 → |blocks φ i j R b σ| ≤ n * variance φ i ν R) ∧
    P.mean (signal i j _) ν.toMeasure (fun ξ => if ∀ k < K, live act k ξ then 0 else 1) ≤ c₁/2 ∧
    (∀ k ξ, live act k ξ → 1/2 ≤ P.cond (signal i j _) ν.toMeasure k G ξ) ∧
    ∃ (A : ℝ) (L T J : ℕ) (H : ↥(slab s (thickness n) R) → ℕ) (v : ℝ), 1 ≤ L ∧ 0 < v ∧
      v ≤ 1 ∧ 1 ≤ J ∧ ∀ b, P.mean (signal i j _) ν.toMeasure (variation (Report.final (J := J))
        (coef P.site m A L T H v) Report.table act
        (P.column (signal i j _) ν.toMeasure G (scaled i j ν R _) (blocks φ i j R b))) ≤
          variance φ i ν R ^ 2 * (C * τ + (n:ℝ)^(-(p:ℝ))) / 8

theorem outcome (hN : 2 ≤ N.val) (hij : i ≠ j) (hφ : IsWindow φ) (hR : 0 < R)
    (hκ : 0 < κ) (hr : Room N A κ b b₁ b₂ c c₁ p n) (hJ : firstOrder κ n ≤ lastOrder A R)
    (h : Keeping P (signal i j _) pass g)
    (hq : Regular (signal i j (slab s (thickness n) R)) ν.toMeasure)
    (hb : ∀ b ξ σ, g K ξ σ = 1 → |blocks φ i j R b σ| ≤ n * variance φ i ν R)
    (hg : (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - g K ξ σ) ≤ tiny κ b n)
    (u : Guard P (signal i j _) ν.toMeasure (g K) (reserve κ b n) act)
    (hs : P.mean (signal i j _) ν.toMeasure (fun ξ => if ∀ k < K, live act k ξ then 0 else 1) ≤
      (8 + 2/reserve κ b n) * tiny κ b n + fee n + 2 * fee n)
    (hc : StableColumn (u.system h hq) act (scaled i j ν R _) P.site
      (fun x => (x.val 0).toNat) m (lastOrder A R) (firstOrder κ n) R A (radius κ n)
      (C * τ + error n p)) : Outcome i j ν φ s n p R m P c₁ (16 * n^2 * C) τ := by
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 4) hr.four
  have hL : 1 ≤ firstOrder κ n := le_trans (by decide : 1 ≤ 10) hr.low
  refine ⟨g K,act,h.indicator K,h.measurable K,u.known,hg.trans hr.keep,hb,hs.trans hr.loss,
    u.half,A,firstOrder κ n,R,lastOrder A R,fun x => (x.val 0).toNat,radius κ n,hL,
    radius_pos κ hn,radius_le hκ hn,hL.trans hJ,fun a => ?_⟩
  have hvar : 0 ≤ variance φ i ν R := integral_nonneg fun _ => sq_nonneg _
  exact (transfer_column h hq u (tame_scaled hN hij R _) (tame_blocks hφ.compact hR a).1
    (mul_nonneg (Nat.cast_nonneg _) hvar) (hb a) _ _ _ hc).trans (pay_column hr.four p _ C τ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
