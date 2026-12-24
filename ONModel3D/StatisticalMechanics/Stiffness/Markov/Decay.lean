module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CorrelationDecay

/-! The spins of any set inside one lattice plane predict a transverse spin
component no better than the pairing of this component with its mirror image,
which decays like the inverse distance from the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane
open QuantumFieldTheory.SpinField.OrderedPhase QuantumFieldTheory.SpinField.OrderedPhase.Spectral
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i : Fin 3} {c : ℤ}

/-- One spin component at one site. -/
def component (u : SpinSpace N) (x : Site) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => ⟪u,(σ x).val⟫_ℝ,
    continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))⟩

theorem component_dependsOn (u : SpinSpace N) (x : Site) :
    DependsOn (⇑(component u x)) ({x} : Set Site) :=
  fun _ _ h => congrArg (fun s : Spin N => ⟪u,s.val⟫_ℝ) (h x rfl)

private theorem integral_pair (hν : IsPhase β ν) {u : SpinSpace N}
    (hu : ⟪u,magnetization ν⟫_ℝ = 0) (x y : Site) :
    (∫ σ, component u x σ * component u y σ ∂ν.toMeasure) = corr ν (probe ν u) (y-x) := by
  have h (s : Spin N) : probe ν u s = ⟪u,s.val⟫_ℝ := by
    rw [probe_apply,inner_sub_right,hu,sub_zero]
  rw [← corr_shift hν.stationary (probe ν u) x y]
  simp only [h]
  rfl

theorem exists_overlap_le (hβ : 0 < β) (hν : IsPhase β ν) {u : SpinSpace N}
    (hu : ⟪u,magnetization ν⟫_ℝ = 0) : ∃ C : ℝ, 0 < C ∧
      ∀ (i : Fin 3) (c : ℤ) (T : Set Site), T ⊆ level i c → ∀ x : Site,
        overlap ν T (component u x) (component u x) ≤ C / (1 + |((x i - c : ℤ) : ℝ)|) := by
  obtain ⟨C,hC,hd⟩ := exists_probe_decay (reflectionPositive_of_maximal hβ hν.stationary
    hν.gibbs hν.length) u
  refine ⟨C,hC,fun i c T hT x => (overlap_mono hT _).trans ?_⟩
  have key (z : Site) (hz : z ∈ lower i c) :
      overlap ν (level i c) (component u z) (component u z) ≤
        C / (1 + |((z i - c : ℤ) : ℝ)|) := by
    have hm : StronglyMeasurable[observed N (lower i c)] (⇑(component u z)) :=
      stronglyMeasurable_of_dependsOn ((component_dependsOn u z).mono
        (Set.singleton_subset_iff.mpr hz))
    have hs := integral_mirror_sq hβ hν (memLp_two u z) hm
    have he : overlap ν (level i c) (component u z) (component u z) =
        corr ν (probe ν u) (z - mirror i c z) := by
      simp only [overlap,← sq]
      rw [← hs]
      exact integral_pair hν hu (mirror i c z) z
    rw [he]
    refine (le_abs_self _).trans ((hd _).trans ?_)
    refine div_le_div_of_nonneg_left hC.le (by positivity) (add_le_add le_rfl ?_)
    have h₁ := dist_le_pi_dist (z - mirror i c z) 0 i
    rw [Pi.sub_apply,mirror_apply,Pi.zero_apply,Int.dist_eq] at h₁
    refine le_trans ?_ h₁
    push_cast
    rw [show (z i : ℝ) - (2*c - z i) - 0 = 2*(z i - c) by ring,abs_mul,abs_two]
    linarith [abs_nonneg ((z i : ℝ) - c)]
  rcases le_total (x i) c with hx | hx
  · exact key x hx
  · have hx' : mirror i c x ∈ lower i c := by
      change mirror i c x i ≤ c
      rw [mirror_apply]
      omega
    have he : overlap ν (level i c) (component u x) (component u x) =
        overlap ν (level i c) (component u (mirror i c x)) (component u (mirror i c x)) := by
      refine integral_congr_ae ?_
      filter_upwards [given_mirror hβ hν (i := i) (c := c) (integrable (component u x) ν)]
        with σ hσ
      have hr : given ν (level i c) (component u (mirror i c x)) σ =
          given ν (level i c) (component u x) σ := hσ
      rw [hr]
    rw [he]
    refine (key _ hx').trans_eq ?_
    rw [mirror_apply,show 2*c - x i - c = -(x i - c) by ring,Int.cast_neg,abs_neg]
where
  memLp_two (u : SpinSpace N) (z : Site) : MemLp (⇑(component u z)) 2 ν.toMeasure :=
    (component u z).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)

theorem exists_overlap_pair_le (hβ : 0 < β) (hν : IsPhase β ν) {u : SpinSpace N}
    (hu : ⟪u,magnetization ν⟫_ℝ = 0) : ∃ C : ℝ, 0 < C ∧
      ∀ (i : Fin 3) (c : ℤ) (T : Set Site), T ⊆ level i c → ∀ (x y : Site) (d : ℝ), 0 ≤ d →
        d ≤ |((x i - c : ℤ) : ℝ)| → d ≤ |((y i - c : ℤ) : ℝ)| →
          |overlap ν T (component u x) (component u y)| ≤ C / (1 + d) := by
  obtain ⟨C,hC,h⟩ := exists_overlap_le hβ hν hu
  refine ⟨C,hC,fun i c T hT x y d hd hx hy => ?_⟩
  have hb {z : Site} (hz : d ≤ |((z i - c : ℤ) : ℝ)|) :
      √(overlap ν T (component u z) (component u z)) ≤ √(C / (1 + d)) :=
    Real.sqrt_le_sqrt ((h i c T hT z).trans
      (div_le_div_of_nonneg_left hC.le (by positivity) (add_le_add le_rfl hz)))
  refine (abs_overlap_le ν T _ _).trans ((mul_le_mul (hb hx) (hb hy) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity)))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
