module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream.Longitudinal

/-! Every compact smooth divergence-free velocity has a compact currentOf potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream

open Critical Filter MeasureTheory QFTInfra.Foundation
open Motion (Velocity Solenoidal)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open Selection.Network.Eliminate.Origin.Cap.Traction (current_solenoidal)
open scoped Topology ContDiff

variable {i j : Fin 3} {R s t : ℝ} {x : Point 2} {f : Point 2 → ℝ}

theorem compact_add {P Q : Potential} (hp : Compact P) (hq : Compact Q) : Compact (P+Q) :=
  fun i j => (hp i j).add (hq i j)

theorem stream_add (P Q : Potential) : currentOf (P+Q) = currentOf P + currentOf Q := by
  have he (i : Fin 3) : velocity (P+Q) i = velocity P i + velocity Q i := by
    simp only [velocity,Pi.add_apply,add_sub_add_comm,map_add,Finset.sum_add_distrib]
  funext i x
  exact congrArg (fun f : RealTest => f x) (he i)

theorem exists_potential {v : Velocity} (hv : Solenoidal v) :
    ∃ P : Potential, (∀ i j, HasCompactSupport ⇑(P i j)) ∧ v = currentOf P := by
  obtain ⟨P,w,hP,hw,h₁,hw₀,_⟩ := eliminate hv 0
  obtain ⟨Q,y,hQ,hy,h₂,hy₁,he⟩ := eliminate hw 1
  obtain ⟨T,z,hT,_,h₃,hz₂,hz⟩ := eliminate hy 2
  have h₀ : z = 0 := by
    funext j
    fin_cases j
    · exact hz 0 (he 0 hw₀)
    · exact hz 1 hy₁
    exact hz₂
  refine ⟨P + (Q+T),compact_add hP (compact_add hQ hT),?_⟩
  rw [h₁,h₂,h₃,h₀,add_zero,stream_add,stream_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream
end
