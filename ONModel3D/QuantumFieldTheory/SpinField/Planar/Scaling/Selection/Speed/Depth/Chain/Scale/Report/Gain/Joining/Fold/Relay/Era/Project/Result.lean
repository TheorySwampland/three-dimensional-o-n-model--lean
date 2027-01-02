module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Payment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Conclude the finite projected renewal estimate at the original column, using one and the same measured system at every delay. -/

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

theorem result (a : ι)
    (M : ℕ → ℕ → κ → κ → ℝ) (W Z : ℕ → ι → ℕ → ℝ)
    (hm : m ≤ n) (hc : (m:ℝ) ≤ A) (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hd : δ ≤ A)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hsmall : ρ^m ≤ δ)
    (ht : ∀ i, Estimate S b R (S.outside n i) X n k ρ A)
    (hM : ∀ l < m, ∀ q ≤ k, ∀ i c, |(T₀) i l c q-M l q i c| ≤ δ)
    (hW : ∀ l < m, ∀ q ≤ k, ∀ c, W l c q =
      ∑ p : κ × κ, M l q p.1 p.2 * (B.fold (a,p.1)*B.spread (p.2,c)))
    (hp : ∀ l < m, ∀ q ≤ k, ∀ c, |(∑ d, W l d q * B.fold (d,c)) -
      ∑ i, B.fold (a,i) * M l q i c| ≤ δ)
    (hu : ∀ j ≤ m, ∀ c q, q ≤ k →
      |(∑ i, B.fold (c,i) * (U₀) j i q) - Z j c q| ≤ (fee B+1)*δ) :
    |Z 0 a k - recent W Z m k| ≤ cost B k ρ * A^2 * δ := by
  have h₀ := (abs_sub_comm ..).trans_le (hu 0 (Nat.zero_le _) a k le_rfl)
  have ha := renewal B a M W Z hm (zero_le_one.trans hA) hδ hd hρ hρ'.le ht hM hW hp
    (fun j _ hj => hu j hj)
  have hb : |(∑ i, B.fold (a,i) * (U₀) 0 i k) -
      ∑ i, B.fold (a,i) * recent ((T₀) i) U₀ m k| ≤ fee B * (charge κ k ρ * A^2 * ρ^m) := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine Lag.Axis.folded B a _ (mul_nonneg (mul_nonneg (charge_nonneg κ k hρ') (sq_nonneg A))
      (pow_nonneg hρ _)) (fun i => ?_)
    exact tail S b R (S.outside n i) X n k hm hρ hρ' hA (ht i)
  exact (abs_sub_le _ _ _).trans ((add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h₀ hb)) ha).trans
      (payment B k hρ' hA hc hδ hsmall))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project
end
