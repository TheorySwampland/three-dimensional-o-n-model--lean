module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Tail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Estimate both sides of each retained cut using the physical rate, even when the intermediate arm only has a coarse price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project

open Finset Network WordJet PowerSeries
open Lag.Axis (fee fee_nonneg)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) {A δ ρ : ℝ} {m n k : ℕ}

variable {Ω : Type} [Fintype Ω] {S : System Ω κ}
    {b R : ℝ} {X : Ω → Direction}

local notation "T₀" => fun i => arm S b (S.outside n i) n
local notation "U₀" => value S b R X n

def price (k : ℕ) := ((k:ℝ)+1) * capacity κ ι (fee B+1) (2*fee B*spreadCost B)

theorem price_nonneg (k : ℕ) : 0 ≤ price B k := by
  have hp := fee_nonneg B
  have hs := spread_nonneg B
  unfold price capacity
  positivity

theorem renewal (a : ι)
    (M : ℕ → ℕ → κ → κ → ℝ) (W Z : ℕ → ι → ℕ → ℝ)
    (hm : m ≤ n) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hd : δ ≤ A)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (ht : ∀ i, Estimate S b R (S.outside n i) X n k ρ A)
    (hM : ∀ l < m, ∀ q ≤ k, ∀ i c, |(T₀) i l c q-M l q i c| ≤ δ)
    (hW : ∀ l < m, ∀ q ≤ k, ∀ c, W l c q =
      ∑ p : κ × κ, M l q p.1 p.2 * (B.fold (a,p.1)*B.spread (p.2,c)))
    (hp : ∀ l < m, ∀ q ≤ k, ∀ c, |(∑ d, W l d q * B.fold (d,c)) -
      ∑ i, B.fold (a,i) * M l q i c| ≤ δ)
    (hu : ∀ j, 1 ≤ j → j ≤ m → ∀ c q, q ≤ k →
      |(∑ i, B.fold (c,i) * (U₀) j i q) - Z j c q| ≤ (fee B+1)*δ) :
    |(∑ i, B.fold (a,i) * recent ((T₀) i) U₀ m k) - recent W Z m k| ≤
      price B k * m * A * δ := by
  have h₀ (l) (hl : l < m) (q) (hq : q ≤ k) (i c : κ) : |(T₀) i l c q| ≤ A :=
    ((ht i).term (n-(l+1)) (by omega) c q hq).trans
      (mul_le_of_le_one_right hA (pow_le_one₀ hρ hρ'))
  have h₁ (j) (hj : 1 ≤ j) (hj' : j ≤ m) (i : κ) (q) (hq : q ≤ k) :
      |(U₀) j i q| ≤ A :=
    (ht i).column (n-j) (by omega) i q hq
  have h₂ (l) (hl : l < m) (c) (q) (hq : q ≤ k) :
      |W l c q| ≤ (2*fee B*spreadCost B)*A :=
    coefficient B a c (fun i d => (T₀) i l d q) (M l q) _ hA hd (h₀ l hl q hq)
      (hM l hl q hq) (hW l hl q hq c)
  refine (compare B.fold a T₀ U₀ W Z h₂ ?_ h₁ hu).trans_eq (by unfold price; ring)
  intro l hl c q hq
  exact intertwine B a c (fun i d => (T₀) i l d q) (M l q) (fun d => W l d q)
    hδ (hM l hl q hq) (hp l hl q hq c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project
end
