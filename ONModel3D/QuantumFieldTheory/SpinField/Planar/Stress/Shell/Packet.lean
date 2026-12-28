module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Profile

/-!
# The six-pair plane norm is bounded by its radial profile

This is a comparison at equal, nonzero widths. In particular it does
not require joint convergence of two point-splitting widths.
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

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B u : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

def packet (Δ B : ℝ) (A : Tensor) (hu : 0 < u) (hsmall : u ≤ 1 / 2) (i : Index) : Atom where
  point := ![u • dir i, -(u • dir i)]
  label := ![color i, color i]
  coeff := Insertion.Radial.coefficient Δ B u A i
  distinct := (face hu (hsmall.trans_lt (by norm_num)) i).distinct
  nonzero := (face hu (hsmall.trans_lt (by norm_num)) i).nonzero
  inner j := by
    fin_cases j <;> simpa [radius_neg, radius_face hu] using hsmall

theorem packet_magnetic (Δ B : ℝ) (A : Tensor) (hu : 0 < u) (hsmall : u ≤ 1 / 2) (i : Index) :
    (packet Δ B A hu hsmall i).magnetic = face hu (hsmall.trans_lt (by norm_num)) i := rfl

theorem packet_radial (hc : G.IsConformal (fun _ => Δ)) (B : ℝ) (A : Tensor) (hu : 0 < u)
    (hsmall : u ≤ 1 / 2) :
    form G Δ (packet Δ B A hu hsmall) (packet Δ B A hu hsmall) = profile G Δ B A A (u * u) := by
  exact product_face hc hu (hsmall.trans_lt (by norm_num)) hu (hsmall.trans_lt (by norm_num)) A A B

theorem packet_mirror_of_four (hm : MatchesFour G K)
    (A : Tensor) (hu : 0 < u) (hsmall : u ≤ 1 / 2) :
    form G Δ (push Δ (packet Δ B A hu hsmall)) (packet Δ B A hu hsmall) =
      planePair K Δ B A 2 u := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold push
  rw [bracket_left]
  congr 1
  have hx := plane_pair_injective hu (hsmall.trans_lt (by norm_num : (1:ℝ) / 2 < 2)) i j
  refine Eq.trans ?_ (hm ![color i, color i, color j, color j] _ hx)
  unfold spin
  apply congrArg₂ (G 4)
  · funext k
    fin_cases k <;> rfl
  · funext k
    fin_cases k <;> rfl

theorem packet_mirror (ht : IsConformalStressTensor μ K Δ B G T)
    (A : Tensor) (hu : 0 < u) (hsmall : u ≤ 1 / 2) :
    form G Δ (push Δ (packet Δ B A hu hsmall)) (packet Δ B A hu hsmall) =
      planePair K Δ B A 2 u :=
  packet_mirror_of_four (ht.magnetization 4) A hu hsmall

/-- Uniform comparison for all face polarizations and all radii up to 1/2. -/
theorem packet_le_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ)) (hm : MatchesFour G K)
    (A : Tensor) (hu : 0 < u) (hsmall : u ≤ 1 / 2) :
    planePair K Δ B A 2 u ≤ profile G Δ B A A (u * u) := by
  rw [← packet_mirror_of_four (B := B) hm A hu hsmall, ← packet_radial hc B A hu hsmall]
  exact contract_of_four hν hS h hc hm _

theorem packet_le (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (A : Tensor) (hu : 0 < u) (hsmall : u ≤ 1 / 2) :
    planePair K Δ B A 2 u ≤ profile G Δ B A A (u * u) :=
  packet_le_of_four hν hS h ht.conformal (ht.magnetization 4) A hu hsmall

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
