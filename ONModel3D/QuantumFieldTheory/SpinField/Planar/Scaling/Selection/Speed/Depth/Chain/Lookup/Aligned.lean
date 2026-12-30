module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Balance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Propagation

/-! The two marker coordinates of every iterate of a balanced lookup
are translated and transform by the signed color permutations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Signed joined read_eq)
open Tag (Bits Color marginal)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J A : Type} [Fintype A]

open StatisticalMechanics PhaseDiagram Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Recovery.Layer.Band.Tree (combine child)
local notation "Ω" => SpinConfiguration 2

variable (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Bits)) {L : ℕ}

def transmit (y : Word Bits m) : Law Bits :=
  marginal <| D <| Tag.panel (fun i => Mask.weight (Stair.stencil m (Tag.tests ψ f i)))
    (fun j => Mask.weight (Stair.stencil m (g j))) m z y

theorem push_marginal (p : Site → Law (A × Bits)) (i : Site) :
    marginal (Tree.push (update ψ f g m z D) p i) =
      (Law.array fun d => marginal (p (child m i d))).bind (transmit ψ f g m z D) := by
  apply Tag.array_bind
  intro y
  unfold update transmit Tag.panel Draw.step
  refine congrArg (fun x => marginal (D x)) ?_
  funext k
  cases k <;> rfl

variable {D}

theorem transmit_move (h : Balanced D) (c : Color) (y : Word Bits m) :
    c.Carries (transmit ψ f g m z D y) (transmit ψ f g m z D fun i => c.bits (y i)) := by
  rw [transmit,transmit,panel_action]
  exact h c _

theorem aligned_push {X : Ω → Site → Law (A × Bits)} (h : Balanced D) (hX : Tag.Aligned L X) :
    Tag.Aligned (combine m L) (fun σ => Tree.push (update ψ f g m z D) (X σ)) where
  continuous i a := by
    simp_rw [push_marginal, Law.bind_mass, Law.mean, Law.array]
    exact continuous_finsetSum _ fun y _ =>
      (continuous_finsetProd _ fun d _ => hX.continuous (child m i d) (y d)).mul continuous_const
  translated σ i := by
    rw [push_marginal,push_marginal]
    have he (d : ↥(box m)) : marginal (X σ (child m i d)) =
        marginal (X (StatisticalMechanics.shift (center 0 (combine m L) i) σ) (child m 0 d)) := by
      rw [hX.translated, Tag.translate_child, hX.translated (StatisticalMechanics.shift _ σ)]
    simp only [he]
  rotated c U hc σ i := by
    rw [push_marginal,push_marginal]
    exact Color.Carries.bind (fun d => hX.rotated c U hc σ (child m i d))
      (transmit_move ψ f g m z h c)

theorem aligned {P : Sensor (A × Bits) 0 L} (h : Balanced D) (hP : Tag.Aligned L P.read) (n : ℕ) :
    Tag.Aligned (combine (Tree.extent m n) L)
      (Tree.iterate (update ψ f g m z D) P n).output.read := by
  let K := update ψ f g m z D
  have he : (Tree.iterate K P n).output.read =
      fun σ => (Tree.push K)^[n+1] (P.read σ) := funext fun σ => Tree.iterate_read _ _ _ _
  rw [he]
  clear he
  induction n with
  | zero => exact aligned_push ψ f g m z h hP
  | succ n ih =>
    simp only [Tree.extent,Tree.combine_assoc,Function.iterate_succ_apply' _ (n+1)]
    exact aligned_push ψ f g m z h ih
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
