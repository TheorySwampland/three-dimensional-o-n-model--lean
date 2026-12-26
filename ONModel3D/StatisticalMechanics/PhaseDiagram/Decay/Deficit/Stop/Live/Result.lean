module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Scale.Ready

/-! Uniform stopping tests for the low observations of a face-by-face
protocol. The live-slot margin supplies the current test through the
last-sweep estimate of onset/last.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report Filter
open Schatten (norm)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
  (rate rate_le raw_eq scaled_le)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R n P₀ L : ℕ} {δ κ p C A v b c τ : ℝ}

/-- Choose the number of reports at fixed geometry and strength. The
resulting test is predictable and independent of the other checks on the
same record. It yields both the provisional improvement and the low
split with its additional square-root saving in the moving terms. -/
theorem Ready.result (H : Ready δ κ p P₀ C n)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hA : 0 ≤ A) (hL : 1 ≤ L) (hv : 0 < v)
    (hy : 1 ≤ unit i j ν R) (hR : n ≤ R) (hZ : Zero.Pinched i j ν R C)
    (hi : Initial i j ν R (thickness n) (tiny κ b n) c ((n:ℝ)^(-((P₀:ℝ)+1))))
    (hc : δ ≤ c) (hτ : 0 < τ) (hτ' : τ ≤ 1) (γ c₁ C₁ : ℝ) :
    ∃ m₀ : ℕ, ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ (K m : ℕ)
      (P : Protocol ↥(slab s (thickness n) R) K)
      (step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K), m₀ ≤ m →
      Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁ →
      let q := signal i j (slab s (thickness n) R)
      let Q := scaled i j ν R (slab s (thickness n) R)
      let d := δ/100
      let a := (n:ℝ)^(-d)
      let t := (n:ℝ)^(-(5*d/4))
      let ω := (n:ℝ)^(-(P₀:ℝ))
      let x := (n:ℝ)^(-((P₀:ℝ)+1))
      ∀ {I : Type} {pass : I → Record K → SpinConfiguration N → ℝ}
        {g : ℕ → Record K → SpinConfiguration N → ℝ}
        (h : Keeping P q pass g) (hreg : Regular q ν.toMeasure),
        P.total q ν.toMeasure (fun ξ σ => 1 - g K ξ σ) ≤ tiny κ b n →
        ∃ f : ℕ → Record K → Prop, (∀ k, Known k (f k)) ∧
          (∀ k < K, ∀ ξ, f k ξ → Margin P m k (center P q ν.toMeasure (g K) k ξ) Q δ) ∧
          ∀ {act}, ∀ u : Guard P q ν.toMeasure (g K) (reserve κ b n) act, (∀ k ξ, act k ξ → f k ξ) →
            let S := u.system h hreg
            ∃ (ι : Type) (_ : Fintype ι) (W : Threshold ι K), W.cost (Control.shrink κ n) ≤ fee n/4 ∧
              (∀ ξ, ¬ f (S.time ξ) ξ → ∃ l, W.level l ≤ W.X l ξ) ∧
              ∀ B ≥ (1:ℝ), W.Bounded S.chance.tree B →
                Replies S Q P.site m (rate P (unit i j ν R)) (P.keepDrift q (g K))
                  p δ B (t*√τ+x) x →
                W.Better S.chance.tree B (Control.shrink κ n) ∧
                ∃ X : LowSplit S Q P.site m (Slice.slabScale s (thickness n) R hA hL hv)
                  p δ B a, X.l = 4*τ ∧ X.Charges (a*(√τ+ω)) := by
  have h := H.prices τ hτ'
  have h₀ := h.limits 1 le_rfl
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp
    (eventually_many i j ν R (thickness n) hτ.le h₀.pos δ h.positive)
  refine ⟨m₀,fun s _ hs K m P step hm' hf => ?_⟩
  intro q Q d a t ω x I pass g hk hreg hcost
  let O : Observation i j ν P g m τ :=
    ⟨hN,hij,hy,hτ.le,hτ',step,γ,c₁,C₁,hf,I,pass,hk,hreg⟩
  have h₁ := O.prepare (H.large.trans hR) hs (thickness_ge H.large hR) (thickness_le H.large)
    h₀.mark (h₀.upper.trans (by norm_num)) hc h.positive.le hZ H.initial hi hcost (hm m hm')
  exact h₁.apply h hA hL hv (Balance.reserve_le κ b n)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
