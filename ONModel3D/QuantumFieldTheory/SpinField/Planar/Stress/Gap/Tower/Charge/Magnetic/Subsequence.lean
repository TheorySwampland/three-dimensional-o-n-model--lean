module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total

/-! All recognized local actions and the total charge are realized on a
single joint sublimit of the prescribed sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {B C : ℝ}
    {R : ℕ → ℕ+} {φ : ℕ → ℕ}

theorem subsequence_all [Countable ι] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop)
    (hs : Shell.Visitor.Schedule Δ B z (mesh ∘ n) R C) (hm : Matched ν z Δ B n R)
    (hd : ∀ i, ∃ d : ℝ, (Y i).Degree d)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : PointSource.Collection ι),
      PointSource.Joint ν (fun i => (Y i).along (hφ.comp hψ).tendsto_atTop) H ∧
      Empty H τ ∧ Total H τ ∧ Magnetic H τ σ Δ ∧ StressLaw H τ := by
  obtain ⟨ψ,hψ,F,hF⟩ := extract hν ht hn hd φ hφ
  have hb := (hφ.comp hψ).tendsto_atTop
  choose d hD using hd
  have hd' (i) := (hD i).along hb
  have hs' := schedule_along hs hb
  have hτ' := stress_along hn hs hb hτ
  obtain ⟨he,hM,hT⟩ := laws hν hS h ht hB hl (hn.comp hb) hs' (hm.along hb) hd'
    hF (spin_along hb hσ) hτ'
  have hz : Total F τ :=
    Empty.total he hν ht (hn.comp hb) hs' hF hτ' (fun i => ⟨d i,hd' i⟩)
  exact ⟨ψ,hψ,F,hF,he,hz,hM,hT⟩

theorem subsequence [Countable ι] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop)
    (hs : Shell.Visitor.Schedule Δ B z (mesh ∘ n) R C) (hm : Matched ν z Δ B n R)
    (hd : ∀ i, ∃ d : ℝ, (Y i).Degree d)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : PointSource.Collection ι),
      PointSource.Joint ν (fun i => (Y i).along (hφ.comp hψ).tendsto_atTop) H ∧
      Empty H τ ∧ Total H τ ∧ Magnetic H τ σ Δ := by
  obtain ⟨ψ,hψ,F,hF,he,hz,hM,_⟩ :=
    subsequence_all hν hS h ht hB hl hn hs hm hd hσ hτ φ hφ
  exact ⟨ψ,hψ,F,hF,he,hz,hM⟩

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
