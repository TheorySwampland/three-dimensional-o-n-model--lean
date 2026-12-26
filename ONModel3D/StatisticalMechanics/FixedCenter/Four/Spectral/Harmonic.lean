module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Price
import Mathlib.Tactic

/-! The conditional second harmonic has exactly its unconditional expectation
at every site, including sites chosen adaptively. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

open Filter
open Upper (probability slack)
open scoped Topology
variable {u α L : ℝ}

open Variance (chance chance_mono chance_add chance_const_mul tame_test tame_const)
open Upper (tail atypical)
variable {B r M q : ℝ}

def harmonic (a b : Fin N) (i : T) (τ : Config T N) := tip a i τ^2 - tip b i τ^2

omit [Fintype T] in
theorem continuous_harmonic (a b : Fin N) (i : T) : Continuous (harmonic a b i) :=
  ((continuous_tip a i).pow 2).sub ((continuous_tip b i).pow 2)

variable {Q : (DyadicTorus k → Bool) → History (DyadicTorus k) N}

theorem harmonic_sum (hab : a ≠ b) (w : Pressure.Window β a b k u s h)
    (hQ : Reads a b Q) (p : ℝ) :
    let H := dyadicAction β a b k s h
    let A := fun ω σ i => look hab H (harmonic a b i) (Q ω σ) σ
    (∀ ω, Tame (fun σ => ∑ i, A ω σ i)) ∧
      chance p H (fun ω σ => ∑ i, A ω σ i) ≤ 2*u^4*V := by
  intro H A
  have hH : Continuous H := continuous_dyadicAction β a b k s h
  have ht (i : Λ) (ω) : Tame (fun σ => A ω σ i) :=
    Variance.tame_look hab hH (continuous_harmonic a b i) (hQ ω).2.1
  have hmean (i : Λ) (ω) : mean H (fun σ => A ω σ i) = mean H (harmonic a b i) :=
    Record.mean_adapted hab hH (continuous_harmonic a b i) (hQ ω).1 (hQ ω).2.1
  have hc (i : Λ) : chance p H (fun ω σ => A ω σ i) = Pressure.second β a b k s h :=
    Variance.chance_const (hmean i) (Compare.mean_pendant_site β (dyadicProjection k) s h a b i
      (fun t => t.val a ^ 2 - t.val b ^ 2))
  refine ⟨fun ω => Precise.tame_sum _ (fun i => ht i ω), ?_⟩
  rw [chance_sum hH ht]
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm V]
  exact mul_le_mul_of_nonneg_right w.bound (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
