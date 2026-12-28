module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Direction

/-!
# The kernel does not see the listing of its arguments

Renaming the currents and the spins changes neither the kernel at small
widths nor its limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B : ℝ} {C S C' S' : Type} [Fintype C] [Fintype S] [DecidableEq C]
    [Fintype C'] [Fintype S'] [DecidableEq C']
    {v : C → Point 2} {x : C ⊕ S → Point 2}

theorem packed_reindex (hp : Permutes K) (B : ℝ) (τ : C' ≃ C) (σ : S' ≃ S) (w : C → ℝ)
    (l : S → Fin 2) (hi : Injective (ends v w x)) :
    packed K Δ B (v ∘ τ) (w ∘ τ) (l ∘ σ) (x ∘ Equiv.sumCongr τ σ) = packed K Δ B v w l x := by
  let g : (C' × Bool) ⊕ S' ≃ (C × Bool) ⊕ S :=
    Equiv.sumCongr (Equiv.prodCongr τ (Equiv.refl Bool)) σ
  have he : ends (v ∘ τ) (w ∘ τ) (x ∘ Equiv.sumCongr τ σ) = ends v w x ∘ g := by
    funext k
    rcases k with ⟨c, b⟩ | s <;> rfl
  have hl (s : C → Bool) : labels (s ∘ τ) (l ∘ σ) = labels s l ∘ g := by
    funext k
    rcases k with ⟨c, b⟩ | r <;> rfl
  rw [packed, packed]
  congr 1
  · exact Equiv.prod_comp τ fun c => strength Δ B (w c)
  · refine (Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl Bool)) _ _ fun s => ?_).symm
    change (∏ c, sign (s c)) * word K (labels s l) (ends v w x) =
      (∏ c, sign (s (τ c))) * word K (labels (s ∘ τ) (l ∘ σ)) _
    rw [he, hl, word_congr hp hi g, Equiv.prod_comp τ fun c => sign (s c)]

omit [DecidableEq C] [DecidableEq C'] in
theorem small_reindex (τ : C' ≃ C) : Tendsto (fun w : C → ℝ => w ∘ τ) (small C) (small C') := by
  intro P hP
  obtain ⟨ρ, hρ, h⟩ := small_iff.mp hP
  exact small_iff.mpr ⟨ρ, hρ, fun w hw => h _ fun c => hw (τ c)⟩

omit [DecidableEq C] in
theorem ends_eventually (hv : ∀ c, radius (v c) = 1) (hx : Injective x) :
    ∀ᶠ w in small C, Injective (ends v w x) := by
  obtain ⟨a, _, ha, _, _, hs⟩ := compact_apart (isCompact_singleton (x := x)) (by simpa using hx)
  exact small_iff.mpr ⟨a, ha, fun w hw =>
    ends_injective hv hw ((hs x rfl).1.mono (by linarith)) ha⟩

theorem value_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (hv : ∀ c, radius (v c) = 1) (hx : Injective x) :
    Tendsto (fun w => packed K Δ B v w l x) (small C) (𝓝 (value K Δ B l v x)) :=
  limitOf_tendsto hν hS h ht B l [] hv hx

theorem value_reindex (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (τ : C' ≃ C) (σ : S' ≃ S) (l : S → Fin 2) (hv : ∀ c, radius (v c) = 1)
    (hx : Injective x) :
    value K Δ B (l ∘ σ) (v ∘ τ) (x ∘ Equiv.sumCongr τ σ) = value K Δ B l v x := by
  have h₁ := (value_tendsto hν hS h ht B (l ∘ σ) (v := v ∘ τ) (fun c => hv (τ c))
    (hx.comp (Equiv.sumCongr τ σ).injective)).comp (small_reindex τ)
  refine tendsto_nhds_unique h₁ ((value_tendsto hν hS h ht B l hv hx).congr' ?_)
  filter_upwards [ends_eventually hv hx] with w hw
  exact (packed_reindex (permutes_of_conformal (magneticExtension_conformal hν hS h))
    B τ σ w l hw).symm

theorem value_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (hv : ∀ c, radius (v c) = 1) (hx : Injective x) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (value K Δ B l v) x :=
  limitOf_smooth hν hS h ht B l [] hv hx

/-- Without currents the kernel is the magnetic one. -/
theorem value_empty (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    [IsEmpty C] (l : S → Fin 2) (v : C → Point 2) (hx : Injective x) :
    value K Δ B l v x = word K l (x ∘ Sum.inr) := by
  have hv : ∀ c, radius (v c) = 1 := fun c => isEmptyElim c
  refine tendsto_nhds_unique (value_tendsto hν hS h ht B l hv hx)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [ends_eventually hv hx] with w hw
  have hp := permutes_of_conformal (magneticExtension_conformal hν hS h)
  have he (s : C → Bool) : word K (labels s l) (ends v w x) = word K l (x ∘ Sum.inr) := by
    rw [← word_congr hp hw (Equiv.emptySum (C × Bool) S).symm]
    rfl
  simp [packed, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
