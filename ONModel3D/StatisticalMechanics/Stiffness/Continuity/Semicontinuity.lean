module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.State
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Amplitude
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Stiffness
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit

/-! Along the phases with a fixed direction of the mean, the response of a
rotation and the transverse spin amplitude are upper semicontinuous in the
inverse temperature. A vanishing generator has no positive response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open PhaseDiagram QuantumFieldTheory.SpinField.OrderedPhase
open scoped InnerProductSpace Topology

/-- The states of maximal mean along one unit vector, one for each temperature. -/
def IsPhaseFamily {N : ℕ+} (e : Spin N) (ν : ℝ → ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ β : ℝ, 0 < β → IsTranslationInvariant (ν β) ∧ IsGibbsState β (ν β) ∧
    magnetization (ν β) = spontaneousMagnetization N β • e.val

variable {N : ℕ+} {e : Spin N} {ν : ℝ → ProbabilityMeasure (SpinConfiguration N)}

theorem isPhaseFamily_zeroState (e : Spin N) :
    IsPhaseFamily e fun β => ExternalField.zeroState β e :=
  fun _ hβ => ExternalField.zeroState_spec hβ e

theorem IsPhaseFamily.isPhase (hν : IsPhaseFamily e ν) {β : ℝ} (hβ : 0 < β) :
    IsPhase β (ν β) where
  stationary := (hν β hβ).1
  gibbs := (hν β hβ).2.1
  length := by
    rw [(hν β hβ).2.2,norm_smul,norm_eq_of_mem_sphere,mul_one,
      Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]

theorem IsPhaseFamily.reflectionPositive (hν : IsPhaseFamily e ν) {β : ℝ} (hβ : 0 < β) :
    QFTInfra.LatticeMaximalCorrelation.IsReflectionPositiveState (ν β).toMeasure :=
  reflectionPositive_of_maximal hβ (hν.isPhase hβ).stationary (hν.isPhase hβ).gibbs
    (hν.isPhase hβ).length

/-- A nonnegative response coefficient is upper semicontinuous in the temperature. -/
theorem response_upper (hν : IsPhaseFamily e ν) {T : SpinSpace N →L[ℝ] SpinSpace N}
    (hT : T.adjoint = -T) {ρ : ℝ → ℝ} (h : ∀ β, 0 < β → HasResponse β (ν β) T T (ρ β))
    {β₀ : ℝ} (hβ : 0 < β₀) (h0 : 0 ≤ ρ β₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝[Set.Ioi 0] β₀, ρ β < ρ β₀ + ε := by
  have hs : ∀ᶠ β in 𝓝[Set.Ioi (0:ℝ)] β₀, 0 < β := self_mem_nhdsWithin
  have hc : Tendsto ν (𝓝[Set.Ioi 0] β₀) (𝓝 (ν β₀)) := continuousOn_phase hν β₀ hβ
  have hb : Tendsto (fun β : ℝ => β) (𝓝[Set.Ioi 0] β₀) (𝓝 β₀) := nhdsWithin_le_nhds
  exact stiffness_lt hT (hs.mono fun β hβ => hν.reflectionPositive hβ) (hν.reflectionPositive hβ)
    (hs.mono h) (h β₀ hβ) h0 (fun j x => tendsto_pairing hc hb T j x)
    (tendsto_contact hc hb T 0) hε

/-- The transverse amplitude is upper semicontinuous where the magnetization is positive. -/
theorem amplitude_upper (hν : IsPhaseFamily e ν) {u : SpinSpace N} (hu : ‖u‖ = 1)
    (hue : ⟪u,e.val⟫_ℝ = 0) {A : ℝ → ℝ}
    (h : ∀ β, 0 < β → 0 < spontaneousMagnetization N β → HasSpinAmplitude (ν β) e (A β))
    {β₀ : ℝ} (hβ : 0 < β₀) (hm : 0 < spontaneousMagnetization N β₀) (h0 : 0 ≤ A β₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝[{β | 0 < β ∧ 0 < spontaneousMagnetization N β}] β₀, A β < A β₀ + ε := by
  classical
  let D : Set ℝ := {β | 0 < β ∧ 0 < spontaneousMagnetization N β}
  have hs : ∀ᶠ β in 𝓝[D] β₀, β ∈ D := self_mem_nhdsWithin
  have hle : 𝓝[D] β₀ ≤ 𝓝[Set.Ioi 0] β₀ := nhdsWithin_mono _ fun β h => h.1
  have hc : Tendsto ν (𝓝[D] β₀) (𝓝 (ν β₀)) := (continuousOn_phase hν β₀ hβ).mono_left hle
  have hx (β : ℝ) (hd : β ∈ D) : ∃ F : Momentum → ℂ, HasSymbol (spinKernel (ν β) u u) 0 F ∧
      Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A β : ℂ)) := by
    obtain ⟨F,hF,hp⟩ := h β hd.1 hd.2 u u
    refine ⟨F,hF,?_⟩
    rwa [real_inner_self_eq_norm_sq,hu,hue,zero_mul,sub_zero,one_pow,mul_one] at hp
  have hex (β : ℝ) : ∃ F : Momentum → ℂ, β ∈ D → HasSymbol (spinKernel (ν β) u u) 0 F ∧
      Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A β : ℂ)) := by
    by_cases hd : β ∈ D
    · obtain ⟨F,hF⟩ := hx β hd
      exact ⟨F,fun _ => hF⟩
    · exact ⟨0,fun h => absurd h hd⟩
  choose F hF using hex
  have hd₀ : β₀ ∈ D := ⟨hβ,hm⟩
  have hden {β : ℝ} (hd : β ∈ D) :
      Density (spinKernel (ν β) u u) (fun t => (F β (toZone t)).re) := by
    have hr := hν.reflectionPositive hd.1
    have hk := component_autocov hr u
    rw [← hk]
    exact autocov_density hr (component_local (ν β) u) (by rw [hk]; exact (hF β hd).1)
  have hpos {β : ℝ} (hd : β ∈ D) (k : Momentum) (hk : k ∈ interior zone) (h0 : k ≠ 0) :
      0 ≤ (F β k).re := spin_nonneg (hν.reflectionPositive hd.1) (hF β hd).1 hk h0
  refine amplitude_lt (ν₀ := ν β₀) (hs.mono fun β hd => hν.reflectionPositive hd.1)
    (hs.mono fun β hd => (hF β hd).1) (hs.mono fun β hd => (hF β hd).2) ?_ (hF β₀ hd₀).1
    (hF β₀ hd₀).2 h0 hε
  exact ⟨hs.mono fun β hd => hden hd,hs.mono fun β hd => hpos hd,hden hd₀,hpos hd₀,
    tendsto_spinKernel hc (hs.mono fun β hd => (hν β hd.1).1) (hν β₀ hβ).1 u⟩

/-- A state without rotation current has no positive response. -/
theorem response_zero {β ρ : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hr : QFTInfra.LatticeMaximalCorrelation.IsReflectionPositiveState μ.toMeasure)
    (h : HasResponse β μ (0 : SpinSpace N →L[ℝ] SpinSpace N) 0 ρ) : ρ ≤ 0 := by
  obtain ⟨F,hF,hp⟩ := response_symbol h 0
  have hT : (0 : SpinSpace N →L[ℝ] SpinSpace N).adjoint = -0 := by rw [map_zero,neg_zero]
  have hk : twist β μ (0 : SpinSpace N →L[ℝ] SpinSpace N) 0 0 0 = 0 := by
    funext x
    simp [twist,current]
  have hle := response_le hr hT hF hp (q := 1) (z := 1) one_pos
    (by linarith [Real.two_le_pi]) one_pos (by linarith [Real.two_le_pi])
  rw [hk] at hF
  have hz := HasSymbol.eqOn hF hasSymbol_zero (x := (![0,1,1] : Momentum))
    ⟨mem_interior (by simp [Real.pi_pos]) (by rw [abs_one]; linarith [Real.two_le_pi])
      (by rw [abs_one]; linarith [Real.two_le_pi]),ne_zero_of_coord 1 one_ne_zero⟩
  rwa [hz] at hle

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
