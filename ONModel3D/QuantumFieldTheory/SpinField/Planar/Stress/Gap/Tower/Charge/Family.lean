module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound

/-!
# A finite family closed under the tower reflection

The chosen spectator, the two spins and the nine tensor components
are each accompanied by a reflected copy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge

open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B p C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+}

theorem flip_twice (X : Observable) : flip (flip X) = X := by
  funext ξ
  unfold flip
  refine congrArg X ?_
  funext u
  refine congrArg ξ ?_
  funext i
  by_cases hi : i = 2 <;> simp [axisReflection,hi]

theorem finite_family (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Shell.Visitor.Schedule Δ B z (mesh ∘ n) R C)
    (U : PointSource n) (hd : U.Degree p) :
    ∃ (ι : Type) (_ : Countable ι) (Y : ι → PointSource n) (ρ : ι → ι)
      (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (i : ι),
      (∀ a, ∃ p : ℝ, (Y a).Degree p) ∧
      (∀ a j, (Y (ρ a)).X j = flip ((Y a).X j)) ∧
      (∀ a, (Y (σ a)).X = (PointSource.spin z n a).X) ∧
      (∀ a, (Y (τ a)).X = (PointSource.stress hn hs (Insertion.pair a)).X) ∧ Y i = U := by
  let I := Option (Fin 2 ⊕ Fin 3 × Fin 3)
  let V : I → PointSource n
    | none => U
    | some (.inl a) => PointSource.spin z n a
    | some (.inr s) => PointSource.stress hn hs (Insertion.pair s)
  have hv : ∀ a, ∃ d : ℝ, (V a).Degree d := by
    obtain ⟨D,hD,hspin⟩ := PointSource.spin_power hν hS h ht
    rintro (_ | (a | s))
    · exact ⟨p,hd⟩
    · exact ⟨Δ,(hspin hn a 1).degree hD one_pos⟩
    exact ⟨3,Compact.Active.stress_degree hn hs (Insertion.pair_symm s)⟩
  let Y : Bool × I → PointSource n := fun a =>
    if a.1 then reflected (V a.2) else V a.2
  refine ⟨Bool × I, inferInstance, Y, fun a => (!a.1,a.2),
    fun a => (false,some (.inl a)), fun s => (false,some (.inr s)),
    (false,none), ?_, ?_, fun _ => rfl, fun _ => rfl, rfl⟩
  · rintro ⟨b,a⟩
    obtain ⟨d,hv⟩ := hv a
    cases b
    · exact ⟨d,hv⟩
    exact ⟨d,reflected_degree hv⟩
  rintro ⟨b,a⟩ j
  cases b
  · rfl
  exact (flip_twice ((V a).X j)).symm

end Tower.Charge
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
