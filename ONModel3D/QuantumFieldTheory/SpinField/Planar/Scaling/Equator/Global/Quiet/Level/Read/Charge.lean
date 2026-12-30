module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Probe

/-! A test for conditional information can be restricted to a fixed
interior probe on one arm. Each such probe has a common sequence of
matrix tests for all parameters where it lies in the arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Filter MeasureTheory Set
open UniqueCFT.Entropy.Sweep (ProbeIndex probeBase exists_probe_exhaustion isOpen_probeBase)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {U V Y : Set ℂ}
    {S : ℕ → VonNeumannAlgebra H}

private theorem probe_limit (hξ : ‖ξ‖ = 1) (hM : Seamless M)
    (hc : Crossed U V) (hi : Y ⊆ V \ closure U) (hs : Matrices atTop S (M Y)) :
    Tendsto (fun n => change ξ (S n) (M (U ∩ V)) (M U)) atTop
      (𝓝 (chargeAt ξ (M (U ∩ V)) (M U) (M Y))) := by
  have ht := (hM.planar.matrix _ (hc.first.inter hc.last)
    (hc.first_bounded.subset inter_subset_left)).arm_tendsto hξ
    (hM.planar.matrix _ (hc.first.sdiff isClosed_closure) (hc.first_bounded.subset sdiff_subset))
    hs (hM.planar.locality (disjoint_left.mpr fun _ hx hy => hy.2 (subset_closure hx.2)))
    (hM.planar.locality (disjoint_left.mpr fun _ hx hy => (hi hy).2 (subset_closure hx.1)))
    (hM.planar.locality (disjoint_left.mpr fun _ hx hy => (hi hy).2 (subset_closure hx.1)))
  rwa [← hc.glue hM] at ht

variable {Z : Type*} [MeasurableSpace Z] {F G : Z → Set ℂ}

/-- A fixed open probe in the part contributed by the second region. -/
def probe (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (F G : Z → Set ℂ)
    (Y : Set ℂ) : Z → ℝ≥0∞ :=
  {z | closure Y ⊆ G z \ closure (F z)}.indicator fun z =>
    chargeAt ξ (M (F z ∩ G z)) (M (F z)) (M Y)

theorem measurable_probe (hξ : ‖ξ‖ = 1) (hM : Seamless M)
    (hc : ∀ z, Crossed (F z) (G z)) (hf : Detected F) (hg : Detected G)
    (hs : Detected fun z => G z \ closure (F z)) (hy : IsOpen Y) :
    Measurable (probe ξ M F G Y) := by
  let D := {z | closure Y ⊆ G z \ closure (F z)}
  rcases D.eq_empty_or_nonempty with he|⟨w,hw⟩
  · unfold probe
    rw [show {z | closure Y ⊆ G z \ closure (F z)} = ∅ from he,indicator_empty]
    exact measurable_const
  obtain ⟨S,hS⟩ := hM.planar.matrix Y hy ((hs.bounded w).subset (subset_closure.trans hw))
  have hm (n : ℕ) : Measurable (D.indicator
      fun z => change ξ (S n) (M (F z ∩ G z)) (M (F z))) := by
    have h₁ (f : Z → Set ℂ) (h : Detected f) :
        Measurable fun z => mutualInfo ξ (S n) (M (f z)) :=
      measurable_mutual hξ fun _ ht => h.fixed hξ hM ht _
    exact ((h₁ _ hf).sub (h₁ _ (hf.inter hg))).ennreal_ofReal.indicator (hs.valid Y)
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro z
  change Tendsto _ _ (𝓝 (D.indicator _ z))
  by_cases hz : z ∈ D
  · simp only [indicator_of_mem hz]
    exact probe_limit hξ hM (hc z) (subset_closure.trans hz) hS
  simp only [indicator_of_notMem hz]
  exact tendsto_const_nhds

variable [TopologicalSpace.SeparableSpace H]

omit [MeasurableSpace Z] in
theorem info_eq_iSup (hξ : ‖ξ‖ = 1) (hM : Seamless M) (z : Z)
    (hc : Crossed (F z) (G z)) :
    info ξ M (F z) (G z) = ⨆ i : ProbeIndex, probe ξ M F G (probeBase i) z := by
  rw [info_left hM hc]
  refine le_antisymm ?_ (iSup_le fun i => ?_)
  · obtain ⟨p,hp⟩ := exists_probe_exhaustion (hc.last.sdiff (isClosed_closure (s := F z)))
    obtain ⟨S,hs,hS⟩ := hp.matrices hM.planar (hM.cover 1 one_pos)
      (hc.last.sdiff isClosed_closure) (hc.last_bounded.subset sdiff_subset)
    apply le_of_tendsto (probe_limit hξ hM hc Subset.rfl hS)
    refine Eventually.of_forall fun n => le_iSup_of_le (p n) ?_
    rw [probe,indicator_of_mem (show z ∈ {x | closure (probeBase (p n)) ⊆ G x \ closure (F x)}
      from hp.inside n)]
    exact change_le (hS.factor n) (hs n) _ _ _
  · unfold probe
    by_cases hi : z ∈ {x | closure (probeBase i) ⊆ G x \ closure (F x)}
    · rw [indicator_of_mem hi]
      exact chargeAt_mono _ _ _ (hM.planar.isotone (subset_closure.trans hi))
    rw [indicator_of_notMem hi]
    exact bot_le

theorem measurable_info (hξ : ‖ξ‖ = 1) (hM : Seamless M)
    (hc : ∀ z, Crossed (F z) (G z)) (hf : Detected F) (hg : Detected G)
    (hs : Detected fun z => G z \ closure (F z)) :
    Measurable fun z => info ξ M (F z) (G z) := by
  simp only [fun z => info_eq_iSup hξ hM z (hc z)]
  exact Measurable.iSup fun i => measurable_probe hξ hM hc hf hg hs (isOpen_probeBase i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
