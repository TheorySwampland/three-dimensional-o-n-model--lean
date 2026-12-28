module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Wick

/-!
# A Wick bound uniform over the iterates

Every contraction crossing from the inner pair to the inverted outer
pair is at most one. The only possible short chord on the moving side
has already been included in its cost.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction

namespace Plane

open Scaling

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B : ℝ} {μ : FieldLaw 2} {S : LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

namespace Atom

variable (a b : Atom) (Δ : ℝ)

theorem outside_two (i : Fin 2) : 2 ≤ radius (inversion (a.point i)) := by
  rw [inv_radius (a.nonzero _), ← one_div]
  exact (le_div_iff₀ (radius_pos (a.nonzero i))).mpr (by linarith [a.inner i])

theorem cross (i j : Fin 2) :
    1 ≤ radius (inversion (a.point i) - b.point j) := by
  linarith only [a.outside_two i, b.inner j, radius_sub (inversion (a.point i)) (b.point j)]

def distant : ℝ := radius (inversion (a.point 0) - inversion (a.point 1)) ^ (-2 * Δ)

theorem distant_nonneg : 0 ≤ a.distant Δ := Real.rpow_nonneg (Real.sqrt_nonneg _) _

def outerCost : ℝ := |a.coeff| * (a.magnetic.scale Δ)⁻¹ * (a.distant Δ + 2)

theorem outerCost_nonneg : 0 ≤ a.outerCost Δ :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (a.magnetic.scale_pos _).le))
    (add_nonneg (a.distant_nonneg _) zero_le_two)

theorem wick_bound (hΔ : 0 ≤ Δ) :
    let x : Config 2 4 := Fin.append a.magnetic.outer b.point
    wickSum (fun i j => radius (x i - x j) ^ (-2 * Δ)) ≤
      (a.distant Δ + 2) * (1 + b.peak Δ) := by
  let c (i j : Fin 2) := radius (inversion (a.point i) - b.point j) ^ (-2 * Δ)
  have hc (i j) : c i j ≤ 1 := by
    simpa only [c, Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one (a.cross b i j)
      (show -2 * Δ ≤ 0 by linarith)
  have hs (i j k l) : c i j * c k l ≤ 1 :=
    (mul_le_of_le_one_right (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (hc _ _)).trans (hc _ _)
  change a.distant Δ * b.peak Δ + c 0 0 * c 1 1 + c 0 1 * c 1 0 ≤ _
  linarith only [a.distant_nonneg Δ, b.peak_nonneg Δ, hs 0 0 1 1, hs 0 1 1 0]

end Atom

/-- Agreement of the four scalar legs at separated configurations. -/
def MatchesFour (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) : Prop :=
  ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
    G 4 (.inl ∘ l) x = K 4 l x

theorem bracket_bound_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : MatchesFour G K)
    (a b : Atom) : |bracket G Δ a b| ≤ a.outerCost Δ * b.cost Δ := by
  have hd := a.magnetic.joint_distinct b.magnetic
  have hu := four_wick hν hS h (Fin.append a.label b.label)
    (show Function.Injective (Fin.append a.magnetic.outer b.point : Config 2 4) from hd)
  have hb := hu.trans (a.wick_bound b Δ (one_half_pos.trans h.lower).le)
  rw [bracket, pairing, spin]
  erw [hm (Fin.append a.label b.label) _ hd]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (a.magnetic.scale_pos _))]
  have hs := (a.magnetic.scale_pos Δ).le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hs))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
  unfold Atom.outerCost Atom.cost
  ring

theorem bracket_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (a b : Atom) : |bracket G Δ a b| ≤ a.outerCost Δ * b.cost Δ :=
  bracket_bound_of_four hν hS h (ht.magnetization 4) a b

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
