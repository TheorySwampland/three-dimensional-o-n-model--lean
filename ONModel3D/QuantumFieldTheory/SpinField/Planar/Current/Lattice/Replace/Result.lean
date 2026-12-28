module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Induction

/-!
# The splitting kernel gives all lattice correlations

Conformal covariance contains the symmetry in the insertions and the
linearity in the current polarizations. With the uniform splitting and
the words with one bond this determines every mixed lattice limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}

theorem Splits.of_conformal (hA : SingleAgrees ν z G) (hK : ExtendsSpin K G)
    (hU : Multiple.HasUniformSplitting G Δ B)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hs : ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
      IsLinearMap ℝ fun v : SpinVector => G n (Function.update l i (.inl v)) x) :
    Splits ν z K Δ B G where
  single := hA
  magnetic := hK
  uniform := hU
  linear := ⟨hs, fun n l x hx i => by
    have h := (hc.conserved n l x hx i ()).1
    simpa only [Function.update_eq_self] using h⟩
  permutation := hc.correlations.permutation

/-- The separated part of the lattice current, from the kernel properties
and the statement about one bond. SingleBox is an explicit premise. -/
theorem latticeCorrelations_of_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hb : SingleBox ν)
    (hA : SingleAgrees ν z G) (hK : ExtendsSpin K G) (hU : Multiple.HasUniformSplitting G Δ B)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hs : ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
      IsLinearMap ℝ fun v : SpinVector => G n (Function.update l i (.inl v)) x) :
    HasLatticeCorrelations ν (observable z) G :=
  hasLatticeCorrelations hν hS h ht hb (.of_conformal hA hK hU hc hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
