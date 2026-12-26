module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Sheet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Fee

/-! The diagonal, the rectangular tests and the suborder check on the same record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Report Finset


variable {K R : ℕ} {p δ B ε a : ℝ} {T : Schatten.Tree (Record K)}

/-- The diagonal variable measures the excess over the initial allowance.
The last variable indicates failure of the static suborder test. -/
structure Price (K R : ℕ) where
  diag : Mark R → Record K → ℝ
  heat : Mark R → Mark R → Record K → ℝ
  bad : Record K → ℝ
  diag_nonneg : ∀ I ξ, 0 ≤ diag I ξ
  heat_nonneg : ∀ I I' ξ, 0 ≤ heat I I' ξ
  bad_nonneg : ∀ ξ, 0 ≤ bad ξ

namespace Price

variable (X : Price K R) (hp : 0 < p) (δ : ℝ) (ha : 0 < a)

abbrev Index (R : ℕ) :=
  Mark R ⊕ (Mark R × Mark R) ⊕ (Mark R × Mark R) ⊕ (Mark R × Mark R) ⊕ Unit

/-- The single strong marks are also tested with the weak mark fixed on the other
side. Their levels are enlarged, since the smaller two-mark level suffices for stopping. -/
def tests (X : Price K R) (hp : 0 < p) (δ : ℝ) (ha : 0 < a) : Threshold (Index R) K :=
  let f (u : Mark R × Mark R) := X.heat u.1 u.2
  let hf (u : Mark R × Mark R) := X.heat_nonneg u.1 u.2
  let l (u : Mark R × Mark R) := width δ u.1
  let r (u : Mark R × Mark R) := width δ u.2
  let D := sheet hp one_ne_zero (width δ) (width δ) (width_pos δ) (width_pos δ) X.diag X.diag_nonneg
  let L := sheet hp one_ne_zero l (area δ) (fun _ => width_pos _ _) (area_pos δ) f hf
  let R' := sheet hp one_ne_zero r (area δ) (fun _ => width_pos _ _) (area_pos δ) f hf
  let J := sheet (half_pos hp) (by decide : (2:ℕ) ≠ 0) (area δ) (area δ)
    (area_pos δ) (area_pos δ) f hf
  let E := sheet one_pos one_ne_zero (fun _ : Unit => 1) (fun _ => a)
    (fun _ => one_pos) (fun _ => ha) (fun _ => X.bad) (fun _ => X.bad_nonneg)
  D.mix (L.mix (R'.mix (J.mix E)))

theorem cost_tests (h : 8 ≤ δ * p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (X.tests hp δ ha).cost ε ≤ 30 * ε^(p/2) + a := by
  simp only [tests,Threshold.cost_mix,cost_sheet _ _ _ _ _ _ _ _ hε.le,
    Fintype.sum_unique,Real.rpow_one]
  have h₁ := sum_width R (show 4 ≤ δ * p by linarith)
  have h₂ := sum_area R (show 4 ≤ δ * p by linarith)
  have h₃ := sum_area R (show 4 ≤ δ * (p/2) by linarith)
  have h₄ := Real.rpow_le_rpow_of_exponent_ge hε hε' (show p/2 ≤ p by linarith)
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ε^p by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ε^p by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ε^(p/2) by positivity),
    mul_le_of_le_one_left ha.le hε']

theorem reach (ξ : Record K)
    (h : (∃ I, width δ I ≤ X.diag I ξ) ∨
      (∃ I I', width δ I * width δ I' ≤ X.heat I I' ξ) ∨ 1 ≤ X.bad ξ) :
    ∃ i, (X.tests hp δ ha).level i ≤ (X.tests hp δ ha).X i ξ := by
  rcases h with ⟨I,h⟩ | ⟨I,I',h⟩ | h
  · exact ⟨.inl I,h⟩
  · exact ⟨.inr (.inr (.inr (.inl (I,I')))),h⟩
  · exact ⟨.inr (.inr (.inr (.inr ()))),h⟩

end Price

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
