module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Reflection

/-! The same reflection of the marked grids preserves the centered
readings at each temperature and passes through the Palm averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.LatticeMaximalCorrelation renaming signedPermutation → legacyPerm
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

private theorem reflect_preserving (d : Length.Band) :
    MeasurePreserving Posterior.reflect (XY.freeState d).toMeasure (XY.freeState d).toMeasure := by
  have he : legacyPerm (Equiv.refl _) (fun _ => -1) = Neg.neg := by
    funext x i
    simp [legacyPerm]
  have hm := (Length.input d).reflected.cubic (Equiv.refl _) (fun _ => -1) (fun _ => .inr rfl)
  rw [he] at hm
  exact hm

private theorem read_flip (N : Nets) (W : Grid.Window) (d : Length.Band) (p : Part)
    (he : Function.Even W.value) {ω : Sample}
    (hω : ∀ i, N.anchor (Nets.flip ω) (reverse i) = -N.anchor ω i)
    (i : Nets.Label) (S : Finset Nets.Label) (σ : SpinConfiguration 2) :
    N.read W (XY.freeState d) p (Nets.flip ω) (reverse i) (S.map reverse.toEmbedding)
      (σ ∘ Neg.neg) = N.read W (XY.freeState d) p ω i S σ := by
  let ν := XY.freeState d
  have hm : reverse i ∈ S.map reverse.toEmbedding ↔ i ∈ S := Finset.mem_map' _
  by_cases hi : i ∈ S
  · let T := N.table W ν ω i S hi
    let U := N.table W ν (Nets.flip ω) (reverse i) (S.map reverse.toEmbedding) (hm.mpr hi)
    let e := Finset.equivMap reverse.toEmbedding S
    have hroot : U.root = e T.root := rfl
    have hp (j : ↥S) : U.pos (e j) = -T.pos j := by
      change (N.length i.1)⁻¹ •
        (N.point (Nets.flip ω) (reverse j) - N.point (Nets.flip ω) (reverse i)) = _
      rw [point_flip,point_flip,neg_sub_neg,← neg_sub,smul_neg]
      rfl
    have hs (j : ↥S) (a : Fin 2) (τ : SpinConfiguration 2) :
        U.signal (e j,a) (τ ∘ Neg.neg) = T.signal (j,a) τ :=
      (N.readChannel_flip W he hω i j none a τ).trans (one_mul _)
    have hv (j : ↥S) (b : Posterior.Axis) (a : Fin 2) (τ : SpinConfiguration 2) :
        U.velocity (e j) b a (τ ∘ Neg.neg) = Posterior.parity b * T.velocity j b a τ := by
      change N.factor i j b * N.readChannel W ν (Nets.flip ω)
        (reverse i) (reverse j) (some b) a (τ ∘ Neg.neg) = _
      rw [N.readChannel_flip W he hω]
      exact mul_left_comm _ _ _
    have hc : moveSpin (N.anchor (Nets.flip ω) (reverse i)) (σ ∘ Neg.neg) =
        moveSpin (N.anchor ω i) σ ∘ Neg.neg := by
      rw [hω]
      funext j
      change σ (-(-N.anchor ω i + j)) = σ (N.anchor ω i + -j)
      congr 1
      abel
    unfold Nets.read
    rw [dite_eq_left (hm.mpr hi),dite_eq_left hi,hc]
    exact (Posterior.matches_reflect e hroot hp hs hv).centered_eq (reflect_preserving d)
      (N.depth i.1) p (moveSpin (N.anchor ω i) σ)
  · unfold Nets.read
    rw [dite_eq_right (mt hm.mp hi),dite_eq_right hi]
    rfl

theorem changes_reflect (N : Nets) (b : Bool) (W : Grid.Window) (d : Length.Band)
    (p : Part) (he : Function.Even W.value) (u : Site) :
    ∀ᵐ ω ∂(N.palmLaw b).toMeasure, ∀ σ,
      N.changes W (XY.freeState d) p b ω (-u) (σ ∘ Neg.neg) =
        N.changes W (XY.freeState d) p b (Nets.flip ω) u σ := by
  filter_upwards [(N.palmLaw_ac b).ae_le N.anchor_flip] with ω hω σ
  have hr : (N.overlay W (XY.freeState d) p).Relabel ω (Nets.flip ω) reverse (Equiv.neg Site)
      (fun σ => σ ∘ Neg.neg) :=
    ⟨hω,fun _ => rfl,priority_flip ω,N.cut_flip ω,fun i S _ => read_flip N W d p he hω i S⟩
  have ht := hr.reflect b (-u) (σ ∘ Neg.neg)
  rw [neg_neg,show (σ ∘ Neg.neg) ∘ Neg.neg = σ by funext x; simp] at ht
  exact ht.symm

theorem difference_reflect (N : Nets) (W : Grid.Window) (d : Length.Band) (p : Part)
    (he : Function.Even W.value) (u : Site) (σ : SpinConfiguration 2) :
    N.difference W (XY.freeState d) p (-u) (σ ∘ Neg.neg) =
      N.difference W (XY.freeState d) p u σ := by
  let ν := XY.freeState d
  have h (b : Bool) : N.restored W ν p b (-u) (σ ∘ Neg.neg) = N.restored W ν p b u σ := by
    simp only [Nets.restored,restore,mean,Pi.smul_apply,smul_eq_mul]
    apply congrArg (N.intensity b * ·)
    let F (z : Sample × SpinConfiguration 2) := N.changes W ν p b z.1 u z.2
    let pair (ω : Sample) : Sample × SpinConfiguration 2 := (ω,σ)
    have hF : Measurable F := N.measurable_changes W ν p b u
    have hpair : Measurable pair := measurable_prodMk_right
    have hm : Measurable (F ∘ pair) := hF.comp hpair
    calc
      _ = ∫ ω, N.changes W ν p b (Nets.flip ω) u σ ∂(N.palmLaw b).toMeasure :=
        integral_congr_ae ((changes_reflect N b W d p he u).mono fun _ hh => hh σ)
      _ = _ := (N.preserving_palm_flip b).hasLaw.integral_comp hm.aestronglyMeasurable
  exact congrArg₂ (· - ·) (h true) (h false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
