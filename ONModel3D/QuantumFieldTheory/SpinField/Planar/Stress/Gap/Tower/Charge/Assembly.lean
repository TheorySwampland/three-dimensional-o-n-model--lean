module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Filtration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Joint

/-! # Realizing the stress action from a family closed under charge and secant -/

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
    {ι κ E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {ρ : E → ι}
    {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι} {θ : ι → ι}

theorem Realizes.congr (h : Realizes ν hn hs v U U') {V V' : PointSource n}
    (hu : U.X = V.X) (hu' : U'.X = V'.X) : Realizes ν hn hs v V V' := by
  obtain ⟨α,Z,i,σ,hi,hσ,hw⟩ := h
  refine ⟨α,Z,i,σ,hi.trans hu,hσ,?_⟩
  unfold Tracks
  rw [← hu']
  exact hw

/-- The same joint kernel gives the represented action and all
the local Ward identities with arbitrary real combinations present. -/
theorem of_generators (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hm : Magnetic.Matched ν z Δ B n R)
    (T : Symmetry P) (hc : ClosedSecant P)
    (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p) (hj : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (hθ : ∀ a j, (Y (θ a)).X j = flip ((Y a).X j))
    (f : κ → E) (hf : Submodule.span ℝ (Set.range f) = ⊤)
    (hF : ∀ v j, ∃ x', Realizes ν hn hs v (P.source (f j)) (P.source x')) :
    ∃ F : Realization P Δ B, F.radius = R ∧ F.bound = C := by
  have hJ : PointSource.Joint ν P.source (fun m l => H m (ρ ∘ l)) := by
    have hi := hj.restrict ρ
    refine ⟨hi.analytic, ?_⟩
    intro β hβ m l I
    have hh := hi.converges hβ l I
    have he : PointSource.reading ν P.source l = PointSource.reading ν (Y ∘ ρ) l := by
      funext j x
      simp only [PointSource.reading, Function.comp_apply, hρ]
    rw [he]
    exact hh
  let L : Readings P := ⟨hn,ht,_,hJ⟩
  have hd' := hd
  choose d hD using hd'
  obtain ⟨he,hM,hT⟩ := Magnetic.laws hν hS h ht hB hl hn hs hm hD hj hσ hτ
  have htot : Total H τ := he.total hν ht hn hs hj hτ hd
  have hr (v : Velocity) (j : κ) : ∃ x', Represents H τ ρ v (f j) x' := by
    obtain ⟨x',hx'⟩ := hF v j
    exact ⟨x',hx'.represents hν ht hd hj he hτ (hρ _) (hρ _)⟩
  obtain ⟨A,ha⟩ := action_of_span L T hj hd hρ f hf hr
  exact ⟨⟨L,T,hc,A,R,C,hs,hm,ι,Y,H,ρ,σ,τ,θ,hd,hj,hρ,hσ,hτ,hθ,he,htot,hM,hT,ha⟩,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
