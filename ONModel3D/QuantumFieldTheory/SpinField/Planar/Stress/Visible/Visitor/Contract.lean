module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Empty

/-!
# Visibility through one contracting stress

The only pure magnetic input is the single-leg Ward identity.
For every finite-width spectator word the mixed law follows from
reflection and analytic continuation. The one-shell limit commutes
with successive exterior derivatives before taking the next width
to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

theorem single_of_pure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hl : LegLaw Δ K (Visitor.pure K Δ B)) :
    Single Δ 1 (reading G c) (split G c Δ B) :=
  single_of_mixed hν hS h ht hn hd hG
    (mixed_law hν hS h ht hn hd hG (WardFlux.Single.emptyLaw hν hS h B) hl)

theorem sphere_bound_of_pure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hp : 0 ≤ p) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hl : LegLaw Δ K (Visitor.pure K Δ B)) :
    SphereBound (magneticExtension K) G Δ p c :=
  sphere_bound hν hS h ht hn hp hd hG (single_of_pure hν hS h ht hn hd hG hl)

theorem actions_zero_of_pure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hl : LegLaw Δ K (Visitor.pure K Δ B))
    (bs : List (Point 2)) (hk : p < bs.length)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) :
    actions Δ bs (target G c l) y = 0 :=
  actions_zero hν hS h ht hn hd hG (single_of_pure hν hS h ht hn hd hG hl) bs hk l hy

theorem exists_profile_of_pure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hp : 0 ≤ p) (hd : V.Degree p)
    (hl : LegLaw Δ K (Visitor.pure K Δ B)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (G : ScalarStressKernel 2 (Fin 2)),
      (V.along hφ.tendsto_atTop).Presents ν z G 1 ∧
      (V.along hφ.tendsto_atTop).Profile ν z G ∧
      SphereBound (magneticExtension K) G Δ p c ∧
      ∀ (m : ℕ) (l : Fin m → Fin 2), G m (.inl ∘ l) = K m l := by
  obtain ⟨φ,hφ,G,hp',hG,hK⟩ := hd.exists_presents_derivatives hn hν hS h ht
  exact ⟨φ,hφ,G,hp',hG,sphere_bound_of_pure hν hS h ht (hn.comp hφ.tendsto_atTop)
    hp (hd.along hφ.tendsto_atTop) hG hl,hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
