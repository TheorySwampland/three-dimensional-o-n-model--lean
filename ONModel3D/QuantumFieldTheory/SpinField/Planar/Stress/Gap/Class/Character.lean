module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Mirror

/-!
# Lattice characters on the reflection quotient

The axial and diagonal signs follow from the fixed matrix-element
projector. Equality of all mirror pairings then transports them to
the limiting level.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

open QFTInfra.Lattice.MaximalCorrelation (axisReflection diagonalReflection signedPermutation)

theorem shear_face {X : Observable} (h : Admissible .shear X) (σ : SpinConfiguration 2) :
    X (σ ∘ diagonalReflection 0 1 1 0) = X σ := by
  let s : Fin 3 → Bool := ![false, false, true]
  have hσ : diagonalReflection 0 1 1 0 = signedPermutation (Equiv.swap 0 1) (direction ∘ s) := by
    funext x i
    fin_cases i <;>
      norm_num [diagonalReflection, signedPermutation, Equiv.swap_apply_def, s, direction]
  have hh (τ : SpinConfiguration 2) :
      X τ = projectCoefficient .shear *
        contraction (polarization .shear) (cubicAverage (polarization .shear) X τ) :=
    congrFun (h.2.2.2.2.symm.trans (project_eq_cubicAverage .shear X)) τ
  rw [hσ, hh, hh σ]
  simp only [contraction_shear_polarization, cubicAverage_covariant _ X σ,
    Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  norm_num [s, direction]
  ring_nf
  simp

variable {P : Layer.Model ν n L p H}

def Reads (P : Layer.Model ν n L p H) (F : ℕ → Observable) (x : E) : Prop :=
  ∀ y : L, Tendsto (fun k => mixed ν (F k) ((P.right y).X k) 0
    (twice ⌊(1/2 : ℝ) * n k⌋₊)) atTop (𝓝 (H 1 x y))

theorem reads_left (P : Layer.Model ν n L p H) (x : L) : Reads P (P.left x).X x := by
  intro y
  simpa only [show (2 : ℝ) * (1/2) = 1 by norm_num] using! P.pair _ (by norm_num : (0 : ℝ) < 1/2) x y

variable {F G : ℕ → Observable} {y : E}

theorem Reads.character (hx : Reads P F x) (hy : Reads P G y)
    (hs : Positive (H 1)) (hx' : x ∈ L) (hy' : y ∈ L) (b : ℝ)
    (he : ∀ k σ, G k σ = b * F k σ) : y = b • x := by
  let w : L := ⟨y - b • x, L.sub_mem hy' (L.smul_mem b hx')⟩
  have h := (hx w).const_mul b
  have ht : H 1 y w = b * H 1 x w := by
    refine tendsto_nhds_unique (hy w) (h.congr fun k => ?_)
    simp only [mixed, he, mul_assoc, integral_const_mul]
  apply sub_eq_zero.mp
  apply hs.zero
  change H 1 (y - b • x) w = 0
  rw [map_sub (H 1), LinearMap.sub_apply, map_smul (H 1), LinearMap.smul_apply,
    smul_eq_mul, ht, sub_self]

structure Image (P : Layer.Model ν n L p H) (J : Tier.Space → Module.End ℝ E)
    (Z : Local c n) (x : E) : Prop where
  source : Reads P Z.X x
  axis : ∀ i, Reads P (fun k σ => Z.X k (σ ∘ axisReflection i 0)) (J (Tier.basis i) x)
  face : Reads P (fun k σ => Z.X k (σ ∘ diagonalReflection 0 1 1 0)) (J Tier.face x)

theorem Image.aligned (h : Image P J Z x) (hs : Positive (H 1)) (hx : x ∈ L)
    (hj : ∀ v, Tier.Normal v → ∀ y ∈ L, J v y ∈ L) (hne : x ≠ 0) :
    Tier.Aligned J c x := by
  have haxis (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      J (Tier.basis i) x = Tier.sign c • x := by
    refine h.source.character (h.axis i) hs hx (hj _ (.coord i) _ hx) _ fun k σ => ?_
    cases c with
    | diagonal => simpa only [Tier.sign, one_mul] using (Z.admissible k).diagonal_axis σ i
    | shear => simpa only [Tier.sign, neg_one_mul] using (Z.admissible k).shear_mirror σ i hi
  refine ⟨hne, haxis 0 (.inl rfl), haxis 1 (.inr rfl), ?_, ?_⟩
  · refine (h.source.character (h.axis 2) hs hx (hj _ (.coord 2) _ hx) 1 ?_).trans (one_smul _ _)
    intro k σ
    rw [one_mul]
    cases c with
    | diagonal => exact (Z.admissible k).diagonal_axis σ 2
    | shear => exact (Z.admissible k).shear_axis_two σ
  · refine h.source.character h.face hs hx (hj _ .diagonal _ hx) _ fun k σ => ?_
    cases c with
    | diagonal =>
      simpa only [Tier.sign, neg_one_mul] using
        (Z.admissible k).diagonal_mirror σ 1 (.inl rfl)
    | shear => simpa only [Tier.sign, neg_neg, one_mul] using shear_face (Z.admissible k) σ

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
