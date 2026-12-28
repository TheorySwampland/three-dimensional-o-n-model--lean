module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Result

/-!
# The current kernel from words with one bond

If the box recovery holds and every lattice limit agrees with the split
kernel on words with one bond and any number of spins, all mixed bond
correlations converge to this kernel.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open Lattice.Replace (SingleAgrees latticeCorrelations_of_single)
open SpinOne (spinOneValue)
open Stress.Fixed.Construction.Displacement.Report (SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {G : Mixed}

/-- The identification is needed only for one bond among spins. -/
theorem currentKernel_of_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hb : SingleBox ν)
    (hm : ∀ n l (x : Config 2 n), Function.Injective x → G n (spin ∘ l) x = K n l x)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hs : Multiple.HasPointSplitting K Δ (spinOneValue (K 4) Δ) G)
    (hU : Multiple.HasUniformSplitting G Δ (spinOneValue (K 4) Δ))
    (hl : ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
      IsLinearMap ℝ fun v : SpinVector => G n (Function.update l i (.inl v)) x)
    (hA : SingleAgrees ν z G) : HasCurrentKernel ν z K Δ :=
  ⟨G, ⟨hm, hc, hs, hU.single⟩, latticeCorrelations_of_single hν hS h ht hb hA hm hU hc hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
