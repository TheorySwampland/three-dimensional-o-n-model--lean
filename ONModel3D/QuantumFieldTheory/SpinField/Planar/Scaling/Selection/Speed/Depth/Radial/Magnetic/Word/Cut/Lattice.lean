module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear

/-! Evaluate the free legs as bounded lattice observables. Closing a
piece takes exactly one expectation, leaving all previously closed
factors unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Network NonGaussian MeasureTheory Stress.Fixed
open Network.Eliminate.Wall (Test Outer row column channel erase)
open Finset
open scoped Classical Ring RealInnerProductSpace

variable {α β : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {f : α → Observable} {N : β → ℝ}

namespace Lattice

def factors (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : α → Observable)
    (N : β → ℝ) : Slot α β → ℝ
  | .inl w => ∫ σ, (w.map (fun i => f i σ)).prod ∂ν.toMeasure
  | .inr i => N i

def live (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : α → Observable)
    (N : β → ℝ) (P : Program α β) : Observable :=
  fun σ => P.value (RingHom.id ℝ) (fun i => f i σ) (factors ν f N)

def closed (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : α → Observable)
    (N : β → ℝ) (P : Program α β) : ℝ := P.finish (RingHom.id ℝ) (factors ν f N)

theorem bounded (hf : ∀ i, IsBoundedObservable (f i)) (w : Multiset α) :
    IsBoundedObservable (fun σ => (w.map (fun i => f i σ)).prod) := by
  induction w using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero]
    exact .of_continuous continuous_const
  | cons i w ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (hf i).mul ih

theorem close (ν : ProbabilityMeasure (SpinConfiguration 2)) (hf : ∀ i, IsBoundedObservable (f i))
    (N : β → ℝ) (P : Program α β) :
    closed ν f N P = ∫ σ, live ν f N P σ ∂ν.toMeasure := by
  simp only [closed,Program.finish,live,Program.value,RingHom.id_apply]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const,integral_const_mul]
    rfl
  intro i _
  exact (((bounded hf (P.free i)).integrable ν).const_mul _).mul_const _

theorem shifted (hν : IsFreeBoundaryState betaChi ν)
    (hf : ∀ i, IsBoundedObservable (f i)) (v : Site)
    (P Q : Program α β) {X Y : Observable}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hp : ∀ σ, live ν f N P σ = X (StatisticalMechanics.shift v σ))
    (hq : ∀ σ, live ν f N Q σ = Y (StatisticalMechanics.shift v σ)) :
    closed ν f N (P.mul Q) = ∫ σ, X σ * Y σ ∂ν.toMeasure := by
  have hh (σ) : live ν f N (P.mul Q) σ =
      X (StatisticalMechanics.shift v σ) * Y (StatisticalMechanics.shift v σ) := by
    rw [← hp,← hq,live,Program.value_mul]
    rfl
  rw [close ν hf]
  simp only [hh]
  exact Stress.Fixed.integral_translate hν v (X := X*Y) (hX.mul hY).1

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
