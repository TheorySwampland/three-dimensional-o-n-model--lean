module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior

/-! An irreducible measured plane admits local type I factors. -/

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

open Filter Set UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep

theorem local_split [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    (hV : V ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (ho : Notch.Outer (planeNet G.net))
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs G.vacuum (planeNet G.net) t V) : TypeI.LocalSplit (planeNet G.net) := by
  intro P Q hQ hPQ
  rcases Q.eq_empty_or_nonempty with rfl|hne
  · apply scalar_split
    exact fun _ ha => empty_scalar hm hi (hm.isotone hPQ.subset ha)
  have he := hp.exterior hV ht hΩ hm ho
  obtain ⟨A,B,hP,hQ',h,hi',ha,hb,hd,hA,hB⟩ :=
    windows (G := G) hm hr hh hi he hPQ hQ hne
  exact split_of_finite hΩ h hi' ha hb hd hA hB hP hQ'

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
