module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Lattice
import Mathlib.Tactic

/-! The screening estimate in a phase of maximal magnetization, as the limit of
free regions in a vanishing field along the mean spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane ExternalField
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {e : Spin N} {S A B : Finset Site} {W : Set Site} {κ : Type}
  {T : κ → Finset Site} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean spin of a phase lies on an axis. -/
theorem exists_direction (hν : IsPhase β ν) :
    ∃ e : Spin N, magnetization ν = spontaneousMagnetization N β • e.val := by
  by_cases h : magnetization ν = 0
  · obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
    refine ⟨e,?_⟩
    rw [← hν.length,h,norm_zero,zero_smul]
  · refine ⟨⟨‖magnetization ν‖⁻¹ • magnetization ν,?_⟩,?_⟩
    · rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    · rw [← hν.length]
      exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm

theorem phase_screen [Fintype κ] (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) (hc : Closed S A B T W)
    {u : SpinSpace N} (hu : ‖u‖ = 1) (hue : ⟪u,e.val⟫_ℝ = 0) {m : ℕ} (hA : A.card ≤ m)
    (hB : B.card ≤ m) {F G : C(SpinConfiguration N,ℝ)} (hF : DependsOn (⇑F) (A : Set Site))
    (hG : DependsOn (⇑G) (B : Set Site)) :
    |(∫ σ, F σ * G σ ∂ν.toMeasure) - overlap ν (S : Set Site) F G| ≤
      ‖F‖ * ‖G‖ * price β m * ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, ∑ k,
        |overlap ν (T k : Set Site) (component u x) (component u y)| := by
  classical
  let Ψ (μ : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
    |(∫ σ, F σ * G σ ∂μ.toMeasure) - overlap μ (S : Set Site) F G|
  let Φ (μ : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
    ‖F‖ * ‖G‖ * price β m * ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, ∑ k,
      |overlap μ (T k : Set Site) (component u x) (component u y)|
  have hpass {ι : Type} {l : Filter ι} {μ : ι → ProbabilityMeasure (SpinConfiguration N)}
      {ρ : ProbabilityMeasure (SpinConfiguration N)} (hμ : Tendsto μ l (𝓝 ρ))
      (ho : ∀ (U : Finset Site) (F G : C(SpinConfiguration N,ℝ)),
        Tendsto (fun a => overlap (μ a) (U : Set Site) F G) l (𝓝 (overlap ρ U F G))) :
      Tendsto (fun a => Ψ (μ a)) l (𝓝 (Ψ ρ)) ∧ Tendsto (fun a => Φ (μ a)) l (𝓝 (Φ ρ)) := by
    refine ⟨((((ProbabilityMeasure.continuous_integral_continuousMap (F*G)).tendsto ρ).comp
      hμ).sub (ho S F G)).abs,Tendsto.const_mul _ ?_⟩
    exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      tendsto_finsetSum _ fun k _ => (ho (T k) _ _).abs
  have hpos (h : ℝ) (hh : 0 < h) : Ψ (selectedState N β e h) ≤ Φ (selectedState N β e h) := by
    obtain ⟨h₁,h₂⟩ := hpass (selectedState_spec hN hβ e hh).free
      fun U F G => tendsto_overlap_free F G hN hβ hh
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [eventually_ge_atTop (S ∪ A ∪ B),
      eventually_ge_atTop (Finset.univ.biUnion T)] with Λ hΛ hT
    exact free_screen hβ.le hc hu hue hA hB hΛ
      (fun k => (Finset.subset_biUnion_of_mem T (Finset.mem_univ k)).trans hT) hF hG
  obtain ⟨h₁,h₂⟩ := hpass (tendsto_removal hN hβ hν he)
    fun U F G => tendsto_overlap_removal F G hN hβ hν he
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hpos h hh

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
