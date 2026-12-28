module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Multiplicity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Neutral

/-!
# The visible subspace above degree three

The spectral gap and the recovery of the reflected magnetic words
are common to both cubic components.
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

open Stress.Visible.Spin
open Insertion.Radial.Mirror
open Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {U : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B q δ : ℝ}

theorem Multiplicity.presents (hM : Multiplicity K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hg : Gain K Δ q) (hq : 2 < q)
    (hδ : GapAbove (magneticExtension K) Δ δ) (hp : p ≤ 3+δ)
    (hn : Tendsto n atTop atTop) (hz : V.Presents ν z G 1)
    (hs : SphereBound (magneticExtension K) G Δ p c) :
    ∃ a : ℝ, V.Presents ν z (bareProbe K Δ) a :=
  hM.presents_of_neutral (fun _ hw => reference_neutral hν hS h hw c)
    hν hS h ht hg hq hδ hp hn hz hs

theorem visible_at_gap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hg : Gain K Δ q) (hq : 2 < q) (hδ : GapAbove (magneticExtension K) Δ δ)
    (hl : LegLaw Δ K (Visitor.pure K Δ B)) (hM : Multiplicity K Δ)
    (hp : 0 ≤ p) (hp' : p ≤ 3+δ) (c : Part) :
    Gap.Visible ν z (bareProbe K Δ) c p := by
  intro n hn V hd
  obtain ⟨φ,hφ,G,hz,_,hs,_⟩ := exists_profile_of_pure hν hS h ht hn hp hd hl
  obtain ⟨a,ha⟩ := hM.presents hν hS h ht hg hq hδ hp' (hn.comp hφ.tendsto_atTop) hz hs
  exact ⟨φ,hφ,a,ha⟩

theorem visible_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hl : LegLaw Δ K (Visitor.pure K Δ B))
    (hM : Multiplicity K Δ) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ c : Part, Gap.Visible ν z (bareProbe K Δ) c p := by
  obtain ⟨q,hq,hg⟩ := strict_gain hν hS h ht hs
  obtain ⟨δ,hδ,hδ',hgap⟩ := magnetic_gap hν hS h ht
  exact ⟨3+δ,by linarith,by linarith,visible_at_gap hν hS h ht hg hq hgap hl hM
    (by positivity) le_rfl⟩

theorem visible_of_pure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hl : LegLaw Δ K (Visitor.pure K Δ B))
    (hM : Multiplicity K Δ) :
    ∀ c, ∃ p, 3 < p ∧ Gap.Visible ν z (bareProbe K Δ) c p := by
  obtain ⟨p,hp,_,he⟩ := visible_uniform hν hS h ht hs hl hM
  exact fun c => ⟨p,hp,he c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
