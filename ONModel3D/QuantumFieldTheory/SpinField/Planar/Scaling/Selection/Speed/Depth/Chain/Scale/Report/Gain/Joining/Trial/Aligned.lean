module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Draw

/-! Segregate trial regions uniformly in the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] {R' R L M : ℕ} [Nonempty V]
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R}

/-- At a given site, all phases use the same end of the trial. This allows
the phase average to be taken before the local error is integrated. -/
def Aligned (J : Joint Ω Θ U V R' R) (T : Θ → Pairing V Ω R) (L M : ℕ) : Prop :=
  ∀ i ∈ box (3*R+2*L),
    (∀ t, Nearby (T t) (J.A t i) i (M*L^4)) ∨
    ((∀ t, Distant (T t) (J.A t i)) ∧
      ∀ y z : Word V (8*R), Matches y z → slice i (3*L) y = slice i (3*L) z)

theorem Aligned.localA (h : J.Aligned T L M) :
    ∀ t i, i ∈ box (3*R+2*L) →
      Nearby (T t) (J.A t i) i (M*L^4) ∨
      (Distant (T t) (J.A t i) ∧ ∀ y z : Word V (8*R), Matches y z → slice i (3*L) y = slice i (3*L) z) := by
  intro t i hi
  rcases h i hi with he|⟨he,hf⟩
  · exact Or.inl (he t)
  exact Or.inr ⟨he t,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint
end
