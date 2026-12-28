module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Rate

/-! Allow separate radii for the removed core, the observed region and the ambient volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Construction.WallGate

/-- Inner record at the crossing scale, independently of the window's hole. -/
def firstAt (u s L : ℕ) : Finset Site := window u L ∩ box (2 * s)

def JointAll : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 4 * t →
    ∀ L : ℕ, 64 * (64 * t) ≤ L → ∀ n : ℕ, 4 * L ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    Angle.UniformCross (window u L) (firstAt u (64 * t) L) (last u L) δ →
    PairEstimate (punctured t n) (window u L) (64 * t) L (2 * δ)

def CollarTailAll (P : ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 4 * t →
    ∀ L : ℕ, 64 * (64 * t) ≤ L → ∀ n : ℕ, 4 * L ≤ n →
    Tail (punctured t n) (window u L) (64 * t) L P

open Classical in
def BoundAll (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 4 * t →
    ∀ L : ℕ, 64 * (64 * t) ≤ L → ∀ n : ℕ, 4 * L ≤ n →
      (∑ ω : BondState (window u L) with Bad (64 * t) L ω, weight (punctured t n) ω)
        ≤ C * ((t : ℝ) / L) ^ a

theorem JointAll.basic (h : JointAll) : Joint := by
  filter_upwards [h] with t ht L hL
  exact ht t le_rfl (by omega) L hL (4 * L) le_rfl

theorem CollarTailAll.basic {P : ℝ} (h : CollarTailAll P) : CollarTail P := by
  filter_upwards [h] with t ht L hL
  exact ht t le_rfl (by omega) L hL (4 * L) le_rfl

theorem BoundAll.basic {a : ℝ} (h : BoundAll a) : BandBound a := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht L hL
  exact ht t le_rfl (by omega) L hL (4 * L) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
