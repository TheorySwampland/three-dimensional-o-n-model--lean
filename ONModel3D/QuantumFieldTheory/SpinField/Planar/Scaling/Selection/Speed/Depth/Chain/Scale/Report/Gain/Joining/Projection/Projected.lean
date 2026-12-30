module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Poster

/-! Pass from the source tested against complete coarse words to
the signed one-step estimate in the six-shell trial. The moment
budget is independent of the unobserved phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical RealInnerProductSpace

namespace Projection

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {W : Hilbert p} {a c C ε η d D : ℝ} {L R n : ℕ} {i : Site}

open UniqueCFT.Report (Law)
open Trial (Joint)

variable {Ω Θ U : Type} [Fintype Ω] [Fintype Θ] {R' : ℕ}
    {J : Joint Ω Θ U A R' R}


/-- The mixed term is tested before comparing with a truncated
potential. The constant is shared across translates. -/
def Pair (J : Joint Ω Θ U A R' R) (h : Homogeneous p) (W : Hilbert p)
    (L : ℕ) (a ε : ℝ) : Prop :=
  ∀ i ∈ box (3*R+2*L), ∀ f : Word A (8*R) → ℝ, (∀ y, |f y| = 1) →
    |J.θ.mean (fun t => J.Q.mean (fun ω => f (J.Y ω) * J.A t i ω)) -
      a * (∑ y, entries p (box (8*R)) y * f y) -
        ⟪(Hilbert.tests p).expand (box (8*R)) f,translate h i W⟫| ≤ ε

variable [Nonempty A]

theorem projected (h : Homogeneous p) (hp : ∀ S y, 0 < entries p S y)
    (hd : 0 < d) (hW : Slim hp 2 d D W) (hL : L ≤ R)
    (hm : ∀ i ∈ box (3*R+2*L), ∀ t, J.Q.mean (fun ω => |J.A t i ω|^2) ≤ C)
    (he : Pair J h W L a ε) :
    J.Projected p (canon hp W) L a C (ε + D*(1-exp (-d))⁻¹*exp (-(d*(3*L:ℕ)))) := by
  refine ⟨hm,?_⟩
  intro i hi
  let g := Trial.Joint.target (R := R) (canon hp W) L i
  let u (y : Word A (8*R)) := J.θ.mean (fun t => J.posterior p y (J.A t i))
  have ht : ‖translate h i W - (Hilbert.tests p).expand (box (8*R)) g‖ ≤
      D*(1-exp (-d))⁻¹*exp (-(d*(3*L:ℕ))) := by
    unfold g
    rw [target h hp hL hi W]
    exact away h hd hW (3*L) i
  change ∑ y, entries p (box (8*R)) y * |u y - (a + g y)| ≤ _
  simp only [← sub_sub]
  refine comparison p (fun y => u y - a) g ?_ ht
  intro f hf
  unfold u
  rw [difference J hp f i a]
  exact he i hi f hf

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
