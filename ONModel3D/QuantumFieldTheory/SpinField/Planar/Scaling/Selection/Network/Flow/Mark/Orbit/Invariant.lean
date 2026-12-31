module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Panel

/-! The full span of the printed columns, and likewise the rows, is stable under signed permutations at every physical sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Critical
open Equator.Rigid (normalizedLaw)
open Recovery.Letter.Restart.Symmetry (Signed)
open Eliminate (Label low averaged bandTurn turnList_averaged)
open Finsupp (linearCombination)
open scoped RealInnerProductSpace

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]

def Stable (x : κ → Space J) : Prop :=
  ∀ g : Signed (Fin 2), ∀ i, sign J g (x i) ∈ LinearMap.range (fill (J := J) x)

structure Invariant (b : Book κ) (J : Type) [CommRing J] [Algebra ℝ J] : Prop where
  front : ∀ q, Stable (b.front J q)
  rear : ∀ q, Stable (b.rear J q)

variable {Q : FieldLaw 2} {Δ a u p : ℝ}
    (s : Letter.Packet.Field.Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (c : κ → Label a u →₀ ℝ)

theorem stable_average (f : Label a u → Space J) (hf : ∀ g, Respects g f) :
    Stable (fun i => linearCombination ℝ f (averaged s ho e c i)) := by
  intro g i
  refine ⟨fun j => algebraMap ℝ J ⟪e j,bandTurn s ho (1,g) (e i)⟫,?_⟩
  rw [fill_apply,(hf g).combination,turnList_averaged,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,IsScalarTower.algebraMap_smul J]

theorem invariant (J : Type) [CommRing J] [Algebra ℝ J]
    (d : κ → Mobius.Table.Outside →₀ ℝ) {b : Book κ}
    (c : κ → Label b.lo b.hi →₀ ℝ)
    (hc : b.left = averaged s ho e c) (hd : b.right = averaged s ho e d) : Invariant b J := by
  constructor
  · intro q
    have he : b.front J q = fun i =>
        linearCombination ℝ (direct J b.base b.unit q) (averaged s ho e c i) := by
      funext i
      rw [front,hc]
    rw [he]
    exact stable_average _ _ _ _ _ (fun g => respects_direct g _ _ _)
  intro q
  have he : b.rear J q = fun i =>
      linearCombination ℝ (inverted J b.base b.unit q) (averaged s ho e d i) := by
    funext i
    rw [rear,hd]
  rw [he]
  exact stable_average _ _ _ _ _ (fun g => respects_inverted g _ _ _)

theorem Stable.range {x : κ → Space J} (hx : Stable x) (g : Signed (Fin 2)) (a : κ → J) :
    sign J g (fill x a) ∈ LinearMap.range (fill (J := J) x) := by
  rw [fill_apply,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hx g i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
