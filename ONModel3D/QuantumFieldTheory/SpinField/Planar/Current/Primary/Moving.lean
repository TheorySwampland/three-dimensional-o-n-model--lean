module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Label

/-!
# The pair limit with moving centers and directions

The convergence of the magnetic pairs is uniform in the centers and the
unit directions. The limit can therefore be taken along any family for
which these converge and all widths tend to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}
    {ι : Type} {F : Filter ι}

omit [DecidableEq C] in
theorem tendsto_small {w : ι → C → ℝ} (h : ∀ c, Tendsto (fun i => w i c) F (𝓝[>] 0)) :
    Tendsto w F (small C) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun c =>
    (h c).mono_right nhdsWithin_le_nhds, ?_⟩
  filter_upwards [eventually_all.mpr fun c => (h c).eventually self_mem_nhdsWithin] with i hi
  exact fun c _ => hi c

omit [Fintype C] [DecidableEq C] in
theorem small_component (c : C) : Tendsto (fun w : C → ℝ => w c) (small C) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((continuous_apply c).tendsto' (0 : C → ℝ) 0 rfl).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact hw c (Set.mem_univ c)

omit [DecidableEq C] in
theorem small_neBot : (small C).NeBot := by
  refine (tendsto_small (F := 𝓝[>] (0 : ℝ)) (w := fun t (_ : C) => t) fun _ => tendsto_id).neBot

/-- The limiting value is continuous along unit directions. -/
theorem value_continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) {v : ι → C → Point 2} {v₀ : C → Point 2} {x : ι → C ⊕ S → Point 2}
    {x₀ : C ⊕ S → Point 2} (hv : ∀ᶠ i in F, ∀ c, radius (v i c) = 1)
    (hv₀ : ∀ c, radius (v₀ c) = 1) (hvt : Tendsto v F (𝓝 v₀)) (hxt : Tendsto x F (𝓝 x₀))
    (hx : Injective x₀) :
    Tendsto (fun i => value K Δ B l (v i) (x i)) F (𝓝 (value K Δ B l v₀ x₀)) := by
  rw [value_expand hν hS h ht B l hv₀ hx]
  refine Tendsto.congr' (f₁ := fun i => ∑ j : C → Fin 3, (∏ c, v i c (j c)) *
    value K Δ B l (fun c => axis (j c)) (x i)) ?_ ?_
  · filter_upwards [hv, hxt.eventually (open_injective.mem_nhds hx)] with i hi hi'
    exact (value_expand hν hS h ht B l hi hi').symm
  · refine tendsto_finsetSum _ fun j _ => Tendsto.mul (tendsto_finsetProd _ fun c _ => ?_) ?_
    · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hvt c) (j c)
    · exact (value_smooth hν hS h ht B l (v := fun c => axis (j c))
        (fun c => Multiple.radius_axis _) hx).continuousAt.tendsto.comp hxt

/-- All centers, directions and widths may move at the same time. -/
theorem packed_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) {v : ι → C → Point 2} {v₀ : C → Point 2} {w : ι → C → ℝ}
    {x : ι → C ⊕ S → Point 2} {x₀ : C ⊕ S → Point 2} (hv : ∀ᶠ i in F, ∀ c, radius (v i c) = 1)
    (hv₀ : ∀ c, radius (v₀ c) = 1) (hvt : Tendsto v F (𝓝 v₀)) (hw : Tendsto w F (small C))
    (hxt : Tendsto x F (𝓝 x₀)) (hx : Injective x₀) :
    Tendsto (fun i => packed K Δ B (v i) (w i) l (x i)) F (𝓝 (value K Δ B l v₀ x₀)) := by
  obtain ⟨A, hAx, hs, hA⟩ :=
    LocallyCompactSpace.local_compact_nhds x₀ _ (open_injective.mem_nhds hx)
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (limitOf_uniform hν hS h ht B l [] hA fun y hy => hs hy)
  have hc := value_continuous hν hS h ht B l hv hv₀ hvt hxt hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hw.eventually (hu (ε / 2) (half_pos hε)), hv, hxt.eventually hAx,
    Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)] with i h₁ h₂ h₃ h₄
  have h₅ := h₁ (x i, v i) ⟨h₃, h₂⟩
  refine (dist_triangle_left _ _ (value K Δ B l (v i) (x i))).trans_lt ?_
  exact (add_lt_add h₅ h₄).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
