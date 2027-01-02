module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Ledger

/-! Keep the same outside arm, center and input for both terminal comparisons at every level. The fee of applying the real coarse channel is paid only after summing its children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ]
    {K j k h i n : ℕ} {a δ P C : ℝ}
open Relay (System)
open PowerSeries WordJet

variable {Ω C₀ Y : Type} [Fintype Ω] [Fintype C₀] [Fintype Y] [Nonempty Y]
    {S : C₀ → System Ω κ} {B R : ℝ} {X : C₀ → Ω → Direction}
    {v v' : ℕ → κ → ℕ → ℝ} {t : Fin (n+1) → ℕ}

def Measures (S : C₀ → System Ω κ) (B R : ℝ) (X : C₀ → Ω → Direction)
    (v v' : ℕ → κ → ℕ → ℝ) (t : Fin (n+1) → ℕ) (j k : ℕ) (a : ℝ)
    (y : Y → C₀) : Prop :=
  ∀ q : Fin (n+1), ∀ c : κ, ∃ fine coarse : C₀ → Ω → Direction,
    ∀ h ≤ k, ∃ ρ F₀ A T M Z η : ℝ, Debit κ j n k a ρ F₀ A T M Z η ∧
    (∀ u, Terminal (S u) B R ((S u).outside q c - fine u) (X u) q h ρ F₀ A Z η) ∧
    (∀ m, Terminal (S (y m)) B R ((S (y m)).outside q c - coarse (y m)) (X (y m))
        q h ρ F₀ A Z η) ∧
    (∀ u, |v (t q) c h - coeff h (observed (S u) B R (fine u) (X u) q)| ≤ T) ∧
    |(∑ m, coeff h (observed (S (y m)) B R (coarse (y m)) (X (y m)) q)) -
      Fintype.card Y * v' (t q) c h| ≤ Fintype.card Y * M

theorem Measures.ledger {y : Y → C₀} (h : Measures S B R X v v' t j k a y) :
    Ledger S B R X v v' t j k a := by
  intro q c d hd
  obtain ⟨fine,coarse,hm⟩ := h q c
  obtain ⟨ρ,F₀,A,T,M,Z,η,hb,hf,hc,ht,hv⟩ := hm d hd
  refine ⟨ρ,F₀,A,T,M,Z,η,hb,?_⟩
  intro L hL hl
  exact Relay.Compare.calibrate q c y fine coarse _ _ hb.nonneg hb.decay hb.positive hL
    hb.constant hb.weak hl hf hc ht hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
