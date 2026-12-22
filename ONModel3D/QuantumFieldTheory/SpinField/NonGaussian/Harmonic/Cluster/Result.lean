module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Radial

/-! All signed words rotate jointly. Both two-point profiles depend on Euclidean distance, with the common scale set by the axial lattice readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open Insertion (eval Tag)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (planeConfigRotation planeRotation
  planeRotation_orthogonal rotationPointEquiv exists_planeRotation_product)
variable {Q : Matrix (Fin 3) (Fin 3) ℝ} [f.NeBot]

theorem rotate (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (q : Fin k → Label) (hx : Function.Injective X) (hQ : Q.transpose * Q = 1) :
    Limit.value ν f v q (fun r => Q.mulVec (X r)) = Limit.value ν f v q X := by
  have hu : Function.Injective (fun r => Q.mulVec (X r)) :=
    (rotationPointEquiv Q hQ).injective.comp hx
  rw [resolve h q hu,resolve h q hx]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (orthogonal h hη hη' _ hx hQ)

theorem invariant (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (b : Pair.Mode) (hQ : Q.transpose * Q = 1) (Y : Point 2) :
    Pair.profile ν f v b (Q.mulVec Y) = Pair.profile ν f v b Y := by
  by_cases hy : Y = 0
  · rw [hy,Matrix.mulVec_zero]
  have he : (fun r => Q.mulVec (![Y,0] r)) = ![Q.mulVec Y,0] := by
    funext r
    fin_cases r <;> simp
  rw [Pair.profile,← he]
  exact rotate h hη hη' _ (Pair.distinct hy) hQ

theorem radial (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (b : Pair.Mode) (Y : Point 2) :
    Pair.profile ν f v b Y = Pair.profile ν f v b (Pair.axisPoint (Magnetic.length Y)) := by
  obtain ⟨Q,hQ,he⟩ := Magnetic.axis Y
  rw [← he,invariant h hη hη' b hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
