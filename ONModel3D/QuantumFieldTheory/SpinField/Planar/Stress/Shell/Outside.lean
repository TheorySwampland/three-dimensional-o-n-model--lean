module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside.Cauchy

/-!
# One active stress on an open domain of separated configurations

A single mirror keeps the stress packet on one side and the other
readings on the opposite side. The packet may be any signed family of
pairs. The same bound therefore applies to every difference of two
widths, and the radial four-point profile makes the difference vanish.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

theorem control (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (l : Fin m → Fin 2) (hy : y ∈ domain m) :
    Control G c l y K Δ := by
  obtain ⟨D, hD, hh⟩ := far_bound hn l (source_square hν hS h ht hn hd l) hy
  refine ⟨D, hD, ?_⟩
  intro ι _ a
  have hl := tendsto_finsetSum Finset.univ fun i _ =>
    (test_limit hν hn hG l hy (a i)).const_mul (a i).coeff
  have hu := hl.congr fun j => (combine_pairing ν z (n j) a (far_bounded Z z l y j)).symm
  have he := bound hν hn (spinKernelLimit_of_conformal hν hS h 4) l hy hh a hu Δ
  have hm : Plane.MatchesFour (magneticExtension K) K :=
    fun l x _ => congrFun (magneticExtension_spin K 4 l) x
  exact he.trans (mul_le_mul_of_nonneg_right (Plane.contract_of_four hν hS h
    (magneticExtension_conformal hν hS h) hm a) hD)

theorem exists_limit (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (A : Tensor) (B : ℝ) (l : Fin m → Fin 2) (hy : y ∈ domain m) :
    ∃ u : ℝ, Tendsto (fun δ : ℝ =>
      Gap.Compact.split G c Δ B 1 ![A] ![y 0] ![δ] m l (Fin.tail y))
      (𝓝[>] 0) (𝓝 u) :=
  (control hν hS h ht hn hd hG l hy).exists_limit hν hS h A B

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
