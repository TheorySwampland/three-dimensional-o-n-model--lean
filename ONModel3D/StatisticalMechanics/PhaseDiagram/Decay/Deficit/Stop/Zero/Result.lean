module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Three
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Two

/-! Zero-field inputs for the marked low orders in positive/pinch.md (2), (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- A uniform power of the thickness for both orientations of a marked third
cumulant and for the dyadic fourth sums of the second cumulant. -/
theorem pinched (h : Setting β ν i j) (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1/10000) (C₀ : ℝ) :
    ∃ C ≥ (1:ℝ), Late i j ν η C₀ fun R => Pinched i j ν R C := by
  obtain ⟨C,hC,he⟩ := estimate h (ρ := 1+η) (by linarith) (by linarith) C₀
  obtain ⟨G,hG,hgeo⟩ := Cumulant.Count.geometric_small
  refine ⟨2*C*G,by nlinarith,1,fun R hR hrec s w hs hw hw' => ?_⟩
  have h₁ := he R hR hrec
  have h₂ := hgeo (Nat.log 2 R + 1) (-(1/20)) le_rfl
  refine ⟨h₁.three_le hs hw hw' h₂,fun k hk => ?_⟩
  refine (h₁.two_le hs hw hw' h₂ hk).trans ?_
  have hw₀ : 0 ≤ w := le_trans (by positivity : (0:ℝ) ≤ 1/R) hw
  have h₃ : C ≤ 2*C := by linarith
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
