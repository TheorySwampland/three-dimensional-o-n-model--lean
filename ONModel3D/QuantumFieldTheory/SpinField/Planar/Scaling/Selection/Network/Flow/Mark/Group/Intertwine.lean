module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Coeff

/-! Both lists of endpoint words transform by the matrix of the low-band isometry, with coefficients in the stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group

open Eliminate (Label turnList low averaged bandTurn turnList_averaged)
open Recovery.Letter.Restart.Symmetry (Group3)
open Finsupp (linearCombination)
open Critical
open scoped RealInnerProductSpace

variable {a u : ℝ} {J : Type} [CommRing J] [Algebra ℝ J]

theorem Respects.combination {g : Group3} {f : Label a u → Space J} (hf : Respects g f)
    (c : Label a u →₀ ℝ) :
    action J g (linearCombination ℝ f c) = linearCombination ℝ f (turnList g c) := by
  rw [Finsupp.linearCombination_apply _ c,Finsupp.sum,map_sum,turnList,
    Finsupp.linearCombination_apply _ c,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← IsScalarTower.algebraMap_smul J,map_smul,hf,IsScalarTower.algebraMap_smul J,map_smul,map_smul,
    Finsupp.linearCombination_single,one_smul,IsScalarTower.algebraMap_smul J]

variable {Q : FieldLaw 2} {Δ : ℝ} {κ : Type} [Fintype κ] (s : Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ 44))

def Covariant (x : κ → Space J) : Prop :=
  ∀ (g : Group3) j, action J g (x j) =
    ∑ i, algebraMap ℝ J ⟪e i,bandTurn s.system s.orthogonal g (e j)⟫ • x i

theorem covariant_average (f : Label a u → Space J) (hf : ∀ g, Respects g f)
    (c : κ → Label a u →₀ ℝ) :
    Covariant s e (fun j => linearCombination ℝ f (averaged s.system s.orthogonal e c j)) := by
  intro g j
  rw [(hf g).combination,turnList_averaged,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,IsScalarTower.algebraMap_smul J]

variable (J : Type) [CommRing J] [Algebra ℝ J] {b : Book κ}

theorem covariant_front {c : κ → Label b.lo b.hi →₀ ℝ}
    (hc : b.left = averaged s.system s.orthogonal e c) :
    Covariant s e (b.front J Frame.unit) := by
  have he : b.front J Frame.unit = fun i =>
      linearCombination ℝ (Orbit.direct J b.base b.unit Frame.unit) (averaged s.system s.orthogonal e c i) := by
    funext i
    rw [Orbit.front,hc]
  rw [he]
  exact covariant_average _ _ _ (fun g => direct g _ _) _

theorem covariant_rear {d : κ → Mobius.Table.Outside →₀ ℝ}
    (hd : b.right = averaged s.system s.orthogonal e d) :
    Covariant s e (b.rear J Frame.unit) := by
  have he : b.rear J Frame.unit = fun i =>
      linearCombination ℝ (Orbit.inverted J b.base b.unit Frame.unit) (averaged s.system s.orthogonal e d i) := by
    funext i
    rw [Orbit.rear,hd]
  rw [he]
  exact covariant_average _ _ _ (fun g => inverted g _ _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group
end
