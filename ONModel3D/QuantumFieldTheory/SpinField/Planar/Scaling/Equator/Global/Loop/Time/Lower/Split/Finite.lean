module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Split.Exchange

/-! Type I interpolation from finite information for two separated factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.PulseWord.Algebra

variable {a b c d : H →L[ℂ] H}

open UniqueCFT.Entropy.TypeI

theorem split_of_finite [TopologicalSpace.SeparableSpace H] {P Q : VonNeumannAlgebra H}
    (hΩ : ‖Ω‖ = 1) (h : Apart A B) (hi : FiniteInfo Ω A B)
    (ha : Cyclic A Ω) (hb : Cyclic B Ω) (hd : Cyclic (join A B).commutant Ω)
    (hA : ∀ a ∈ A, a ∈ A.commutant → ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hB : ∀ b ∈ B, b ∈ B.commutant → ∃ c : ℂ, b = c • (1 : H →L[ℂ] H))
    (hP : P ≤ A) (hQ : Q.commutant ≤ B) : Nonempty (Split P Q) := by
  have hv := cyclic_copy h hΩ hi hd
  have hu := cyclic_live h hΩ hA hB hd hv
  obtain ⟨T,ht,hl,hr⟩ := exchange (live_mem h) (copy_mem h) live_proj copy_proj live_copy
    (u := left Ω) (v := right (pair Ω Ω)) rfl rfl hu hv (fun x => joint_live h ha x.fst)
    (fun x => joint_copy h ha hb x.snd)
  exact split_of_exchange hΩ h ht hl hr hP hQ

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
