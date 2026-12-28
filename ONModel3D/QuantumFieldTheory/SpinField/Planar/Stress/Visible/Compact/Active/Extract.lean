module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Outside

/-!
# A common subsequence for a derivative and the reflection probes

Each positive-width comparison uses the assigned profile. The estimates
for a shrinking stress are imposed before passing to the analytic limit,
and the pinned limit is tested on a countable determining set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

variable {s : ℕ → ℝ} {w : ℕ → Config 2 (m+1)} {v : Config 2 (m+1)}

theorem probe_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (A : Tensor) (B : ℝ) (l : Fin m → Fin 2) (i : ℕ) :
    Tendsto (fun t => finite G c Δ B A l t (probe m i)) (𝓝[>] 0)
      (𝓝 (value G c Δ B A l (probe m i))) := by
  obtain ⟨u, hu⟩ := Shell.Outside.exists_limit hν hS h ht hn hd hG A B l (probe_mem m i)
  unfold value active
  rw [hu.limUnder_eq]
  exact hu

theorem grid_probes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (A : Tensor) (B : ℝ) (l : Fin m → Fin 2) (hs : Tendsto s atTop (𝓝[>] 0))
    (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ r in atTop, dist (grid ν Z z Δ B A l [] (s k) (probe m i) r)
      (value G c Δ B A l (probe m i)) < ε := by
  have hv : probe m i ∈ domain m := Shell.Outside.subset m (probe_mem m i)
  have he := (probe_limit hν hS h ht hn hd hG A B l i).comp hs
  filter_upwards [hs.eventually self_mem_nhdsWithin, clear_moving hs hv tendsto_const_nhds,
    Metric.tendsto_nhds.mp he ε hε] with k hk hc hq
  have h₁ := grid_limit (A := A) (l := l) (Δ := Δ) (B := B) hG hn hk hc []
  rw [jet_nil] at h₁
  exact h₁.eventually (Metric.isOpen_ball.mem_nhds hq)

theorem extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2) (I : List (Fin m × Fin 3))
    (hs : Tendsto s atTop (𝓝[>] 0)) (hv : v ∈ domain m) (hw : Tendsto w atTop (𝓝 v)) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∃ H : Config 2 (m+1) → ℝ,
      Candidate (value G c Δ B A l) H ∧
      Tendsto (fun j => jet (finite G c Δ B A l (s (ψ j))) I (w (ψ j))) atTop
        (𝓝 (jet H I v)) := by
  let a := mesh ∘ n
  have ha : Vanishing a := mesh_vanishing.comp hn
  obtain ⟨C,hC,hr⟩ := Shell.Visitor.rows hν hS h ht B ha
  let r := fun k j => Shell.Visitor.width (s k) (a j)
  let P := fun i k j => Shell.Visitor.Row Δ B z C i (a j) (r k j)
  let g := fun k => grid ν Z z Δ B A l I (s k) (w k)
  let d := fun k => jet (finite G c Δ B A l (s k)) I (w k)
  let Q := fun i k => grid ν Z z Δ B A l [] (s k) (probe m i)
  let q := fun i => value G c Δ B A l (probe m i)
  have hg : ∀ᶠ k in atTop, Tendsto (g k) atTop (𝓝 (d k)) := by
    filter_upwards [hs.eventually self_mem_nhdsWithin, clear_moving hs hv hw] with k hk hc
    exact grid_limit hG hn hk hc I
  obtain ⟨ψ,φ,hψ,hφ,hP,he,hq⟩ := select P g d Q q (fun i => hs.eventually (hr i)) hg
    (grid_probes hν hS h ht hn hd hG A B l hs)
  let R (j) := r (ψ j) (φ j)
  have hR : Shell.Visitor.Schedule Δ B z (mesh ∘ n ∘ φ) R C :=
    Shell.Visitor.schedule_of_rows hC tendsto_id (.of_forall hP)
  have hF := full_charts hν hS h ht (hn.comp hφ) (hd.along hφ) hR hA l
  obtain ⟨θ,hθ,H,hH,hL⟩ := normal hF (mesh_vanishing.comp (hn.comp hφ))
  refine ⟨ψ ∘ θ, hψ.comp hθ.tendsto_atTop, H, ⟨hH, ?_⟩, ?_⟩
  · intro i
    have hi : probe m i ∈ domain m := Shell.Outside.subset m (probe_mem m i)
    have h₁ := hL [] (fun _ => probe m i) _ hi tendsto_const_nhds
    rw [jet_nil] at h₁
    exact tendsto_nhds_unique h₁ ((hq i).comp hθ.tendsto_atTop)
  · have h₁ : Tendsto (fun j => g (ψ (θ j)) (φ (θ j))) atTop (𝓝 (jet H I v)) :=
      hL I (w ∘ ψ ∘ θ) v hv (hw.comp (hψ.comp hθ.tendsto_atTop))
    have h₂ := h₁.sub (he.comp hθ.tendsto_atTop)
    simp only [Function.comp_apply, sub_sub_cancel, sub_zero] at h₂
    exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
