module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Monotone
import UniqueCFT.Entropy.WordTransport

/-! Low-energy tests on the opposite algebra. The operator norm can
grow with the target energy, while the remainder is measured after
one quarter of the modular power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H}

def Approximation (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (z : H) (d : ℝ) (N : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∃ Y : Row.self M.commutant,
    expect Ω Y.val = 0 ∧ ‖Y‖ ≤ C * T^d ∧ ‖Row.opposite u v Y - z‖ ≤ C * T^(d-(N:ℝ))

theorem opposite (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (X : Row.self M) :
    ∃ Y : Row.self M.commutant, ‖Y‖ ≤ ‖X‖ ∧ Row.opposite u v Y = Row.quarter u v X ∧
      expect Ω Y.val = ⟪Row.quarter u v X,Ω⟫_ℂ := by
  have w : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨Y,he,hy⟩ := Pass.change_side u v w X
  let J := modularConjugation (standard u v)
  have hm : J.push X.val ∈ M.commutant := by
    rw [← conjugation_image u v]
    exact J.push_mem_image X.property.1
  have hY : Y.val = J.push X.val := by
    refine UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.ext u Y.property.1 hm (fun A _ => ?_)
    rw [he,J.push_apply,show J.act Ω = Ω from modularConjugation_vacuum u v]
    rfl
  refine ⟨Y,?_,hy,?_⟩
  · change ‖Y.val‖ ≤ ‖X.val‖
    rw [hY]
    exact J.push_norm_le _
  rw [← hy]
  exact Quarter.vacuum_pair v w Y.property.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
