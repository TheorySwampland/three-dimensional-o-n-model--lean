module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Reading

/-! Physical one-pair inputs from the three mixture inequalities. All
regularity and sign conditions for the reference readings are supplied
by the easy-plane comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

variable [AddCommGroup T]

theorem diag_input (hab : a ≠ b) (π : Site →+ T) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (c : Fin N) (i : T)
    (hl : ∀ S x k, 0 ≤ Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
      (diagTest b i k) x)
    (hu : ∀ S x k, Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
      (diagTest b i k) x ≤ Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
        (fun _ => 1) x)
    (hg : ∀ S x, h * ∑ k, Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
      (diagTest b i k) x ≤ Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
        (mag hab (pendantAction β π a b s h) univ i) x) :
    Price.Input (Record.law (pendantAction β π a b s h)) (signal c) h
      (harmonic hab (pendantAction β π a b s h) univ i)
      (mag hab (pendantAction β π a b s h) univ i) (fun _ => 1) (diagTest b i) := by
  have g := model hab π hβ hs hh
  exact ⟨continuous_signal c, unit_signal c, g.continuous_harmonic univ i,
    g.continuous_mag univ i, continuous_const, continuous_diagTest b i, g.harmonic_nonneg i univ,
    g.mag_nonneg i univ, fun _ => zero_le_one, hl, hu, hg⟩

theorem pair_input (hab : a ≠ b) (π : Site →+ T) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (c d : Fin N) (i j : T)
    (hl : ∀ S x k, 0 ≤ Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
      (pairTest b d i j k) x)
    (hu : ∀ S x k, Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
      (pairTest b d i j k) x ≤ Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
        (kernel hab (pendantAction β π a b s h) univ i j) x)
    (hg : ∀ S x, h * ∑ k, Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
      (pairTest b d i j k) x ≤ Price.mix S (Record.law (pendantAction β π a b s h)) (signal c)
        (triple hab (pendantAction β π a b s h) univ i j) x) :
    Price.Input (Record.law (pendantAction β π a b s h)) (signal c) h
      (plane hab (pendantAction β π a b s h) univ i j)
      (triple hab (pendantAction β π a b s h) univ i j) (kernel hab (pendantAction β π a b s h) univ i j) (pairTest b d i j) := by
  have g := model hab π hβ hs hh
  exact ⟨continuous_signal c, unit_signal c, g.continuous_plane univ i j,
    g.continuous_triple univ i j, g.continuous_kernel univ i j, continuous_pairTest b d i j,
    g.plane_nonneg i j univ, g.triple_nonneg i j univ, g.kernel_nonneg i j univ, hl, hu, hg⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
