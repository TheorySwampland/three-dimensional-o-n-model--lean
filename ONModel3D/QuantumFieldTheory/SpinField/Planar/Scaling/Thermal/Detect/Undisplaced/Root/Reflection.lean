module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal

/-! Reflection of the paired tables and the budget of one color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian Filter

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {b : Bool} {L M a D q E : ℝ}

theorem single_of_budget (hν : Row β ν) (hL : 1 ≤ L)
    (hM : N.depth b ≤ 4 * M) (hm : 1 ≤ M)
    (h : N.SingleBudget W ν b L E) (he : Real.sqrt E ≤ D * M ^ q * Real.exp (-(a * M))) :
    N.ClipSmall W ν b L a (2 * (clipCoefficient N.k W * D)) (q + 24) M := by
  apply (Nets.clipSmall N) W hν b hL
  intro p
  have hp := clipCoefficient_pos W N.k
  have ht := zero_lt_one.trans_le hm
  refine ((Nets.public_cost N) W hν p b hL h).trans
    ((N.singlePrice_le W hL h.choose hM).trans ?_)
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ clipCoefficient N.k W * M ^ 24)).trans_eq ?_
  rw [Real.rpow_add ht,Real.rpow_ofNat]
  ring

end Nets

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample}

theorem read_flip (hν : Row β ν) (p : Part) (he : Function.Even W.value)
    (hω : ∀ i, N.anchor (flip ω) (reverse i) = -N.anchor ω i)
    (i : Nets.Label) (S : Finset Nets.Label) (σ : SpinConfiguration 2) :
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
    unfold Nets.read
    rw [dite_eq_left (hm.mpr hi),dite_eq_left hi,hc]
    exact Posterior.centered_reflect hν e hroot hp hs hv (N.depth i.1) p (moveSpin (N.anchor ω i) σ)
  · unfold Nets.read
    rw [dite_eq_right (mt hm.mp hi),dite_eq_right hi]
    rfl

theorem relabel_flip (hν : Row β ν) (p : Part) (he : Function.Even W.value)
    (hω : ∀ i, N.anchor (flip ω) (reverse i) = -N.anchor ω i) :
    (N.overlay W ν p).Relabel ω (flip ω) reverse (Equiv.neg Site) (fun σ => σ ∘ Neg.neg) :=
  ⟨hω,fun _ => rfl,priority_flip ω,N.cut_flip ω,fun i S _ => (Nets.read_flip N) W hν p he hω i S⟩

theorem incoming_flip (hν : Row β ν) (p : Part)
    (he : Function.Even W.value) (b : Bool) (u : Site) :
    ∀ᵐ ω ∂Nets.law.toMeasure, ∀ σ,
      ((N.overlay W ν p).update b).stage.incoming ω (-u) (σ ∘ Neg.neg) =
      ((N.overlay W ν p).update b).stage.incoming (flip ω) u σ := by
  filter_upwards [N.anchor_flip] with ω hω σ
  have ht := ((Nets.relabel_flip N) W hν p he hω).reflect b (-u) (σ ∘ Neg.neg)
  rw [neg_neg,show (σ ∘ Neg.neg) ∘ Neg.neg = σ by funext x; simp] at ht
  exact ht.symm

end Nets

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (b : Bool)

variable (W : Grid.Window) (ν : Grid.Law) (p : Part)

theorem changes_reflect (hν : Row β ν) (he : Function.Even W.value)
    (u : Site) :
    ∀ᵐ ω ∂(N.palmLaw b).toMeasure, ∀ σ,
      N.changes W ν p b ω (-u) (σ ∘ Neg.neg) = N.changes W ν p b (flip ω) u σ :=
  (N.palmLaw_ac b).ae_le ((Nets.incoming_flip N) W hν p he b u)

end Nets

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
