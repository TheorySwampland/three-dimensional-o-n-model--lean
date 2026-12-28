module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Point

/-! Joint extraction after an arbitrary prescribed subsequence. The magnetic
and tensor observations follow the same reindexed physical schedule. -/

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

theorem extract [Countable ι] (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, ∃ d : ℝ, (Y i).Degree d)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : PointSource.Collection ι),
      PointSource.Joint ν (fun i => (Y i).along (hφ.comp hψ).tendsto_atTop) H := by
  choose d hD using hd
  obtain ⟨ψ, hψ, F, hF⟩ := PointSource.exists_joint hν ht (hn.comp hφ.tendsto_atTop)
    (V := fun i => (Y i).along hφ.tendsto_atTop) (p := d)
    (fun i => (hD i).along hφ.tendsto_atTop)
  exact ⟨ψ,hψ,F,hF⟩

theorem spin_along (hφ : Tendsto φ atTop atTop)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X) (i : Fin 2) :
    ((Y (σ i)).along hφ).X = (PointSource.spin z (n ∘ φ) i).X :=
  congrArg (fun X => X ∘ φ) (hσ i)

theorem stress_along (hn : Tendsto n atTop atTop)
    (hs : Shell.Visitor.Schedule Δ B z (mesh ∘ n) R C)
    (hφ : Tendsto φ atTop atTop)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (s : Fin 3 × Fin 3) :
    ((Y (τ s)).along hφ).X =
      (PointSource.stress (hn.comp hφ) (schedule_along hs hφ) (Insertion.pair s)).X :=
  congrArg (fun X => X ∘ φ) (hτ s)

theorem known_subsequence [Countable ι] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hs : Shell.Visitor.Schedule Δ B z (mesh ∘ n) R C) (hm : Matched ν z Δ B n R)
    (hd : ∀ i, ∃ d : ℝ, (Y i).Degree d)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (H : PointSource.Collection ι),
      PointSource.Joint ν (fun i => (Y i).along (hφ.comp hψ).tendsto_atTop) H ∧
      Known H σ τ (Multiple.kernel ν z Δ B) := by
  obtain ⟨ψ,hψ,F,hF⟩ := extract hν ht hn hd φ hφ
  have hb := (hφ.comp hψ).tendsto_atTop
  exact ⟨ψ,hψ,F,hF,realize hν hS h ht (hn.comp hb) (schedule_along hs hb) (hm.along hb)
    hF (spin_along hb hσ) (stress_along hn hs hb hτ)⟩

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
