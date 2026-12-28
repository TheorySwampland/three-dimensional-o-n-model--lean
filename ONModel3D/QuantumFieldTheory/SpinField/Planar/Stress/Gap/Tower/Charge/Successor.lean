module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Subsequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Consistent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Fade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Tracked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Generate

/-! # An invisible point realizing a homogeneous charge -/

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

/-- A lattice witness can be selected before choosing a common
subsequence or enlarging the family of labels. -/
def Realizes (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (v : Velocity) (U U' : PointSource n) : Prop :=
  ∃ (ι : Type) (Y : ι → PointSource n) (i : ι) (τ : Fin 3 × Fin 3 → ι),
    (Y i).X = U.X ∧
    (∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X) ∧
    Tracks ν Y i τ v U'

theorem Realizes.along (h : Realizes ν hn hs v U U') {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Realizes ν (hn.comp hφ) (Magnetic.schedule_along hs hφ) v (U.along hφ) (U'.along hφ) := by
  obtain ⟨ι,Y,i,τ,he,hτ,hh⟩ := h
  exact ⟨ι,fun a => (Y a).along hφ,i,τ,congrArg (fun f => f ∘ φ) he,
    Magnetic.stress_along hn hs hφ hτ,hh.along hφ⟩

theorem Realizes.represents (h : Realizes ν hn hs v U U')
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} (hd : ∀ a, ∃ p, (Y a).Degree p)
    (hj : PointSource.Joint ν Y H) (he : Empty H τ)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    {E : Type} {ρ : E → ι} {x x' : E}
    (hu : (Y (ρ x)).X = U.X) (hu' : (Y (ρ x')).X = U'.X) :
    Represents H τ ρ v x x' := by
  obtain ⟨κ,Z,i,σ,hi,hσ,hw⟩ := h
  intro m l y hy
  refine he.of_result hj l hy (Tracked ?_ he hν ht hn hd hj l y hy)
  exact hw.matches (hu.trans hi.symm) hu' (fun s => (hτ s).trans (hσ s).symm)

theorem successor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hm : Magnetic.Matched ν z Δ B n R)
    (hd : U.Degree p) (hu : U.Singlet) (hi : U.Invisible ν (magneticTests z))
    (v : Velocity) :
    ∃ U' : PointSource n, U'.Singlet ∧ U'.Degree (p+1-v.degree) ∧
      U'.Invisible ν (magneticTests z) ∧ Realizes ν hn hs v U U' := by
  obtain ⟨ι,hι,Y,θ,σ,τ,i,hD,hθ,hσ,hτ,rfl⟩ := finite_family hν hS h ht hn hs U hd
  have sub := Magnetic.subsequence hν hS h ht hB hl hn hs hm hD hσ hτ
  have hE : ∀ φ : ℕ → ℕ, ∀ hφ : StrictMono φ, ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
      ∃ H : PointSource.Collection ι,
        PointSource.Joint ν (fun a => (Y a).along (hφ.comp hψ).tendsto_atTop) H ∧
        Empty H τ := by
    intro φ hφ
    obtain ⟨ψ,hψ,H,hH,he,_⟩ := sub φ hφ
    exact ⟨ψ,hψ,H,hH,he⟩
  have hv := consistent_of_subsequence hν hn hθ hE i v
  obtain ⟨D,L,hA⟩ := Flux.approximation_of_subsequence hν ht hn hθ hu hd hs hτ hE
    v.smooth v.killing (fun r _ => v.homogeneous r)
  have hf := fades_of_subsequence (τ := τ) hν hS h hn hσ (by
    intro φ hφ
    obtain ⟨ψ,hψ,H,hH,_,hT,hM⟩ := sub φ hφ
    exact ⟨ψ,hψ,H,hH,hT,hM⟩) hi v
  obtain ⟨U',hU,hD',hi',hw⟩ := hv.select hν ht hn hA hf
  exact ⟨U',hU,hD',hi',ι,Y,i,τ,rfl,hτ,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
