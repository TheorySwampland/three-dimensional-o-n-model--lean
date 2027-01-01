module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Frame

/-! An exterior template may be paired with any bounded input from the mark, including an input carrying all earlier reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

variable {I : Type} {s a : Finset I} {i : I} {f g : I → Observable}

variable {z : I → Site} {l : I → ℕ}

variable (h : Frame μ z l f g D η)
include h

theorem Frame.outer (s : Finset I) (hD : 1 ≤ D) (hν : IsFreeBoundaryState betaChi μ)
    (ho : ∀ i, Disjoint (tile z l i) (box n))
    (hh : Test H K) (hs : DependsOn H (box n : Set Site)) :
    |∫ σ, (word s (localize z f) - word s (localize z g)) σ * H σ ∂μ.toMeasure| ≤
      s.card * (η * (D^s.card * K)) := by
  have ht : IsBoundedObservable H := ⟨hh.1,K,hh.2⟩
  have he : Ready μ z l H :=
    ⟨fun i => (h.leg i).positive,h.apart,fun _ => full hν _,ht,
      fun i => hs.mono fun _ hu hv => disjoint_left.mp (ho i) hv hu⟩
  rw [h.split s ht]
  exact he.compare h.original h.surrogate s hD hh.2 h.cap h.bounded
    (fun i => (h.leg i).infinite hν _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
