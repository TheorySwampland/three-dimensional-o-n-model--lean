module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation

/-! # The eight axis sign choices on the lattice and on the unit shell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

abbrev Signs := Fin 3 → Bool

def sign (s : Signs) (i : Fin 3) : ℝ := direction (s i)

theorem sign_self (s : Signs) (i : Fin 3) : sign s i * sign s i = 1 := by
  unfold sign
  cases s i <;> norm_num [direction]

theorem abs_sign (s : Signs) (i : Fin 3) : |sign s i| = 1 := by
  unfold sign
  cases s i <;> norm_num [direction]

def lattice (s : Signs) : Site → Site := signedPermutation (Equiv.refl _) (direction ∘ s)

theorem lattice_add (s : Signs) (x y : Site) :
    lattice s (x+y) = lattice s x + lattice s y := by
  ext i
  simp [lattice,signedPermutation,mul_add]

theorem lattice_involutive (s : Signs) : Function.Involutive (lattice s) := by
  intro x
  ext i
  cases hs : s i <;> simp [lattice,signedPermutation,hs,direction]

theorem lattice_norm (s : Signs) (x : Site) : ‖lattice s x‖ = ‖x‖ := by
  have he (i : Fin 3) : ‖lattice s x i‖ = ‖x i‖ := by
    cases hs : s i <;> simp [lattice,signedPermutation,hs,direction]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (he i).trans_le (norm_le_pi_norm _ i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (he i).symm.trans_le (norm_le_pi_norm _ i))

def flip (s : Signs) : Point 2 →L[ℝ] Point 2 :=
  ContinuousLinearMap.pi fun i => sign s i • ContinuousLinearMap.proj (R := ℝ) i

theorem flip_apply (s : Signs) (x : Point 2) (i : Fin 3) : flip s x i = sign s i * x i := rfl

theorem flip_position (s : Signs) (a : Spacing) (x : Site) :
    position a (lattice s x) = flip s (position a x) := by
  ext i
  simp [flip_apply,sign,lattice,signedPermutation,position,mul_left_comm]

theorem flip_involutive (s : Signs) : Function.Involutive (flip s) := by
  intro x
  ext i
  rw [flip_apply,flip_apply,← mul_assoc,sign_self,one_mul]

theorem flip_axis (s : Signs) (i : Fin 3) :
    flip s (axis i) = sign s i • axis i := by
  ext j
  by_cases h : j = i
  · subst j
    rfl
  simp [flip_apply,axis,h]

theorem flip_radius (s : Signs) (x : Point 2) : radius (flip s x) = radius x := by
  unfold radius
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flip_apply,mul_pow,sq (sign s i),sign_self,one_mul]

theorem flip_shell (s : Signs) :
    flip s ⁻¹' Visitor.unitShell = Visitor.unitShell := by
  ext x
  simp only [Set.mem_preimage,Visitor.unitShell,Set.mem_ofPred_eq,flip_radius]

theorem flip_preserving (s : Signs) : MeasurePreserving (flip s) volume volume := by
  let Q : Tensor := Matrix.diagonal (sign s)
  have hQ : Q.transpose * Q = 1 := by
    rw [show Q = Matrix.diagonal (sign s) from rfl,Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    simp [sign_self]
  have he : ⇑(flip s) = Q.mulVec := by
    ext x i
    simp [Q,flip_apply,Matrix.mulVec_diagonal]
  rw [he]
  exact NonGaussian.Harmonic.Magnetic.preserving hQ

theorem flip_integral (s : Signs) (f : Point 2 → ℝ) :
    (∫ u in Visitor.unitShell, f (flip s u)) = ∫ u in Visitor.unitShell, f u := by
  have hm : MeasurableEmbedding (flip s) :=
    ((flip s).continuous.measurable).measurableEmbedding (flip_involutive s).injective
  simpa only [flip_shell] using (flip_preserving s).setIntegral_preimage_emb hm f Visitor.unitShell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
