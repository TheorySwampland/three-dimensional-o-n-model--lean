module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FreeRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Synthesis

/-! Vanishing of every forbidden coefficient is retained by the actual signed average, including cancellations in the finite supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter QFTInfra.Foundation
open Selection.Network
open Selection.Network.Eliminate (Label pointVector turned)
open Selection.Letter.Packet.Field.Annulus.Symmetry (moved_point)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Stress Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (Separates combine)
open scoped Classical RealInnerProductSpace Topology

namespace Price

variable {a b Δ : ℝ} {Q : FieldLaw 2}

open Selection.Network.Eliminate (turnList low averaged)
open Selection.Network.Flow (Ends Spectrum)
variable {κ : Type} [Fintype κ] {P : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))

def freeAt (x : Label a b) :=
  ∀ i (m n : ℕ), Clear (((m:ℝ) / n) • x.val.point i)

def freeBook (c : κ → Label a b →₀ ℝ) :=
  ∀ x ∈ Ends.book (averaged s.system s.orthogonal e c), freeAt x

def coefficientAt (x : Label a b) : (Label a b →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun v := v x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem free_turn (g : Group3) (x : FreeLabel a b) : freeAt (turned g x.val) := by
  intro i m n
  have he := congrFun (moved_point g x.val.val) i
  change Clear (((m:ℝ) / n) • (Selection.Letter.Packet.Field.Annulus.Symmetry.moved g x.val.val).point i)
  rw [he]
  exact x.property g i m n

theorem avoid_turn (g : Group3) {x : Label a b} (hx : ¬ freeAt x)
    (v : FreeLabel a b →₀ ℝ) : coefficientAt x (turnList g (extendRow v)) = 0 := by
  have h : (coefficientAt x).comp ((turnList g).comp extendRow) = 0 := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
    change coefficientAt x (turnList g (extendRow (Finsupp.single w 1))) = 0
    have hn : turned g w.val ≠ x := fun he => hx (he ▸ free_turn g w)
    rw [extendRow,Finsupp.linearCombination_single,one_smul,turnList,
      Finsupp.linearCombination_single,one_smul,map_smul]
    change _ • Finsupp.single (turned g w.val) (1:ℝ) x = 0
    rw [Finsupp.single_eq_of_ne (Ne.symm hn),smul_zero]
  exact DFunLike.congr_fun h v

theorem free_book (c : κ → FreeLabel a b →₀ ℝ) : freeBook s e (extendRow ∘ c) := by
  intro x hx
  let : DecidableEq (Label a b) := Classical.typeDecidableEq _
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
  by_contra hn
  apply Finsupp.mem_support_iff.mp hj
  change coefficientAt x (averaged s.system s.orthogonal e (extendRow ∘ c) j) = 0
  simp only [averaged,map_smul,map_sum,Function.comp_apply,avoid_turn _ hn,
    smul_zero,Finset.sum_const_zero]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
