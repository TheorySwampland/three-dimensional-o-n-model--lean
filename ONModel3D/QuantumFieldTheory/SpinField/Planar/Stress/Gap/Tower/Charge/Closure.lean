module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Result

/-! # Cubic closure from the two endpoint measurements on the lattice limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier.Ward (Velocity)
open Shell.Visitor (Schedule)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {v : Velocity} {U U' : PointSource n}
    {hn : Tendsto n atTop atTop} {hs : Schedule Δ B z (mesh ∘ n) R C}
    {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {c : Part} {Z : Local c n}

open Construction.Displacement.Report (SingleBox)

/-- The detection problem is restricted to the systems equipped with
a magnetic realization. The pressure test follows from the same box
estimate used to eliminate the lower level. -/
def EndpointCondition (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (c : Part) (Δ B : ℝ) : Prop :=
  ∀ {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (P : System ν z n E) (F : Realization P Δ B), EndpointTest P F c

theorem EndpointCondition.realizes (he : EndpointCondition ν z c Δ B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    Class.Realizes ν z c Δ B := by
  intro n hn Z hd hi u hu _ b hb
  obtain ⟨φ,hφ,E,hg,hM,P,F,x,hx,hI,hp⟩ := extract_local hν hS h ht hB hl hn hd hi
  exact ⟨φ,hφ,P.carrier,inferInstance,inferInstance,F.filtration.level,
    ⟨F.filtration.tower⟩,(he P F).primary,x,hx,hI,
    tendsto_nhds_unique (hb.comp hφ.tendsto_atTop) (hp u hu)⟩

theorem EndpointTest.zero {F : Realization P Δ B} (he : EndpointTest P F c)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : SingleBox ν)
    {x : P.carrier} (hx : x ∈ P.quotient.space 3)
    (hI : Class.Image (P.quotient.model 3) F.symmetry.J Z x) : x = 0 := by
  by_contra hx'
  obtain ⟨a,ha,h4,_⟩ := fourthAndTail P.free F.readings.twist
  have hp := Screen.pairTest P.free hS h F.readings.twist hs
  have hv := lower_of_singleBox P.free hS h F.readings.twist hs
  exact he.primary.empty F.filtration.tower P.free hS h F.readings.twist F.readings.growing
    hv h4 ha hp hx (hI.aligned (F.filtration.level.heat.positive 1 one_pos)
      hx F.filtration.level.mirror hx')

/-- The prediction goes to zero at every fixed positive physical
height, including heights greater than the reference height. -/
theorem EndpointCondition.null (he : EndpointCondition ν z c Δ B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) (hn : Tendsto n atTop atTop)
    (hd : Z.Degree 3) (hi : Z.Invisible ν (magneticTests z)) : Z.source.Null := by
  intro u hu
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ,hψ,E,hg,hM,P,⟨F⟩,hf⟩ := extract hν hS h ht hB hl (hn.comp hφ)
    (fun _ : Unit => Seed.start (hd.along hφ) (hi.along hφ))
  obtain ⟨x,hx⟩ := hf ()
  have hb : (P.source x).X = ((Z.along hφ).along hψ.tendsto_atTop).X := hx
  have hu' := Readings.project_upper hb ((hd.along hφ).along hψ.tendsto_atTop)
  have hz := (he P F).zero hS h hs hu' (F.readings.project_image F.symmetry 3 hb)
  have hh := (P.project_eq_zero.mp hz) u hu
  rw [hb] at hh
  exact ⟨ψ,hh⟩

theorem EndpointCondition.closedAt (he : EndpointCondition ν z c Δ B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) : ClosedAt ν (magneticTests z) c 3 := by
  intro n hn Z hd hi
  simpa only [Local.source,one_mul,Nat.floor_natCast] using!
    he.null hν hS h ht hB hl hs hn hd hi 1 one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
