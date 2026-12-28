module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Near.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Stage

/-!
# Moving probes for a matched lattice schedule

Take all mixed words on one lattice sequence. Every subsequence has a joint
refinement, and matching on dense probes identifies its values at all
separated configurations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

open Realize (Letter)
open Realize.Near (lattice)

/-- The schedule chosen on dense probes works for arbitrary moving sites
with mutually distinct macroscopic limits. -/
theorem Matched.moving (hm : Matched ν z Δ B n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (l : Fin m → Letter) {y : Config 2 m} {x : ℕ → Fin m → Site}
    (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => lattice ν z Δ B (n j) (R j) l (x j)) atTop
      (𝓝 (Multiple.kernel ν z Δ B m (Sum.map id Insertion.pair ∘ l) y)) := by
  let Y : Letter → PointSource n := Sum.elim (PointSource.spin z n)
    (fun s => PointSource.stress hn hs (Insertion.pair s))
  have hd (a : Letter) : ∃ d, (Y a).Degree d := by
    cases a with
    | inl i =>
      obtain ⟨D,hD,hspin⟩ := PointSource.spin_power hν hS h ht
      exact ⟨Δ,(hspin hn i 1).degree hD one_pos⟩
    | inr s => exact ⟨3,Compact.Active.stress_degree hn hs (Insertion.pair_symm s)⟩
  have hσ (i) : (Y (.inl i)).X = (PointSource.spin z n i).X := rfl
  have hτ (s) : (Y (.inr s)).X = (PointSource.stress hn hs (Insertion.pair s)).X := rfl
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨θ,hθ,hχ⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨ψ,hψ,H,hj,hk⟩ := known_subsequence hν hS h ht hn hs hm hd hσ hτ _ hχ
  have hξ := (hχ.comp hψ).tendsto_atTop
  exact ⟨θ ∘ ψ, Realize.Near.known_tendsto (hn.comp hξ) (schedule_along hs hξ)
    hj (spin_along hξ hσ) (stress_along hn hs hξ hτ) hk l
    (x := x ∘ (φ ∘ θ) ∘ ψ) hy (hx.comp hξ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
