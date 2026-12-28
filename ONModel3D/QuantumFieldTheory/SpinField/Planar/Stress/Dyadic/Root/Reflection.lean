module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Translation

/-! Reflection covariance of the clipped tables and individual marked
changes. The sign of a translational derivative is handled before
averaging the signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample}

theorem readChannel_flip (he : Function.Even W.value)
    (hω : ∀ i, N.anchor (flip ω) (reverse i) = -N.anchor ω i)
    (i j : Label) (b : Option Posterior.Axis) (a : Fin 2) (σ : SpinConfiguration 2) :
    N.readChannel W ν (flip ω) (reverse i) (reverse j) b a (σ ∘ Neg.neg) =
      b.elim 1 Posterior.parity * N.readChannel W ν ω i j b a σ := by
  rw [readChannel,readChannel,N.height_flip,N.point_flip,hω,map_neg,neg_sub_neg,← neg_sub]
  exact W.channel_reflect he _ _ _ _ _ _ _ _ _ _

theorem read_flip (hν : IsFreeBoundaryState betaChi ν) (p : Part) (he : Function.Even W.value)
    (hω : ∀ i, N.anchor (flip ω) (reverse i) = -N.anchor ω i)
    (i : Label) (S : Finset Label) (σ : SpinConfiguration 2) :
    N.read W ν p (flip ω) (reverse i) (S.map reverse.toEmbedding)
      (σ ∘ Neg.neg) = N.read W ν p ω i S σ := by
  have hm : reverse i ∈ S.map reverse.toEmbedding ↔ i ∈ S := Finset.mem_map' _
  by_cases hi : i ∈ S
  · let T := N.table W ν ω i S hi
    let U := N.table W ν (flip ω) (reverse i) (S.map reverse.toEmbedding) (hm.mpr hi)
    let e := Finset.equivMap reverse.toEmbedding S
    have hroot : U.root = e T.root := rfl
    have hp (j : ↥S) : U.pos (e j) = -T.pos j := by
      change (N.length i.1)⁻¹ • (N.point (flip ω) (reverse j) - N.point (flip ω) (reverse i)) = _
      rw [point_flip, point_flip, neg_sub_neg, ← neg_sub, smul_neg]
      rfl
    have hs (j : ↥S) (a : Fin 2) (τ : SpinConfiguration 2) :
        U.signal (e j,a) (τ ∘ Neg.neg) = T.signal (j,a) τ :=
      (N.readChannel_flip W he hω i j none a τ).trans (one_mul _)
    have hv (j : ↥S) (b : Posterior.Axis) (a : Fin 2) (τ : SpinConfiguration 2) :
        U.velocity (e j) b a (τ ∘ Neg.neg) = Posterior.parity b * T.velocity j b a τ := by
      change N.factor i j b * N.readChannel W ν (flip ω)
        (reverse i) (reverse j) (some b) a (τ ∘ Neg.neg) = _
      rw [N.readChannel_flip W he hω]
      exact mul_left_comm _ _ _
    have hc : moveSpin (N.anchor (flip ω) (reverse i)) (σ ∘ Neg.neg) =
        moveSpin (N.anchor ω i) σ ∘ Neg.neg := by
      rw [hω]
      funext j
      change σ (-(-N.anchor ω i + j)) = σ (N.anchor ω i + -j)
      congr 1
      abel
    unfold read
    rw [dite_eq_left (hm.mpr hi),dite_eq_left hi,hc]
    exact Posterior.centered_reflect hν e hroot hp hs hv (N.depth i.1) p (moveSpin (N.anchor ω i) σ)
  · unfold read
    rw [dite_eq_right (mt hm.mp hi),dite_eq_right hi]
    rfl

theorem relabel_flip (hν : IsFreeBoundaryState betaChi ν) (p : Part) (he : Function.Even W.value)
    (hω : ∀ i, N.anchor (flip ω) (reverse i) = -N.anchor ω i) :
    (N.overlay W ν p).Relabel ω (flip ω) reverse (Equiv.neg Site) (fun σ => σ ∘ Neg.neg) :=
  ⟨hω,fun _ => rfl,priority_flip ω,N.cut_flip ω,fun i S _ => N.read_flip W hν p he hω i S⟩

theorem incoming_flip (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (he : Function.Even W.value) (b : Bool) (u : Site) :
    ∀ᵐ ω ∂law.toMeasure, ∀ σ,
      ((N.overlay W ν p).update b).stage.incoming ω (-u) (σ ∘ Neg.neg) =
      ((N.overlay W ν p).update b).stage.incoming (flip ω) u σ := by
  filter_upwards [N.anchor_flip] with ω hω σ
  have ht := (N.relabel_flip W hν p he hω).reflect b (-u) (σ ∘ Neg.neg)
  rw [neg_neg,show (σ ∘ Neg.neg) ∘ Neg.neg = σ by funext x; simp] at ht
  exact ht.symm

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
