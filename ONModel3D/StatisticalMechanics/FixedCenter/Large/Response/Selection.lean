module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Exchange
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.FieldLimit

/-! At zero spontaneous magnetization every vanishing homogeneous field on
growing quotients selects the isotropic reference state, whatever the
relative size of the field, uniform-phase-diagram/ordering/bubble.md, lines
69–75. Every cluster point is a stationary Gibbs state at zero field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory Filter LeeYang PhaseDiagram
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldLaw gibbs_of_field_tendsto)

variable {N : ℕ+} {β : ℝ}

theorem tendsto_isotropic (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    {ι : Type*} {l : Filter ι} {T : ι → Type} [∀ m, AddCommGroup (T m)] [∀ m, Fintype (T m)]
    {p : ∀ m, Site →+ T m} {e : Fin N} {h : ι → ℝ} (hh : Tendsto h l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ m in l, Set.InjOn (p m) (S : Set Site)) :
    Tendsto (fun m => fieldState β (p m) e (h m)) l (𝓝 (isotropicState N β)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u := fun m => fieldState β (p m) e (h m)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht, hg⟩ := gibbs_of_field_tendsto (hh.mono_left hU)
    (fun S => (hp S).filter_mono hU) hu
  rw [← stationary_eq_isotropic_of_zero hβ hz ht hg]
  exact hu

/-- The difference of the longitudinal and one transverse second moment. -/
def gap {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) (e a : Fin N)
    (h : ℝ) : ℝ := mean (tilt β p e h) (fun σ => (σ 0).val e ^ 2 - (σ 0).val a ^ 2)

theorem isotropic_gap (e a : Fin N) :
    ∫ σ, ((σ 0).val e ^ 2 - (σ 0).val a ^ 2) ∂(isotropicState N β).toMeasure = 0 := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap e a)
  let F (σ : SpinConfiguration N) : ℝ := (σ 0).val e ^ 2 - (σ 0).val a ^ 2
  have hc (k : Fin N) : Continuous fun σ : SpinConfiguration N => (σ 0).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_spin N 0)
  have hF : Continuous F := ((hc e).pow 2).sub ((hc a).pow 2)
  have hr := (isotropicState_spec N β).2.2 U
  have h1 : (∫ σ, F σ ∂(isotropicState N β).toMeasure) =
      ∫ σ, F (rotateConfig U σ) ∂(isotropicState N β).toMeasure := by
    conv_lhs => rw [← hr]
    rw [rotateLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (rotateConfig U).measurable.aemeasurable hF.aestronglyMeasurable]
  have h2 (σ : SpinConfiguration N) : F (rotateConfig U σ) = -F σ := by
    have hs (k : Fin N) : (rotateConfig U σ 0).val k = (σ 0).val (Equiv.swap e a k) :=
      swapSpin_apply (a := e) (c := a) (σ 0) k
    simp only [F, hs, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  simp only [h2, integral_neg] at h1
  change ∫ σ, F σ ∂_ = 0
  linarith

/-- The gap is small at small fields, uniformly after the quotient is taken large. -/
theorem exists_gap_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    {T : ℕ → Type} [∀ m, AddCommGroup (T m)] [∀ m, Fintype (T m)] {p : ∀ m, Site →+ T m}
    (hp : ∀ S : Finset Site, ∀ᶠ m in atTop, Set.InjOn (p m) (S : Set Site)) (e a : Fin N)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∃ s, 0 < s ∧ s ≤ h ∧ ∀ᶠ m in atTop, gap β (p m) e a s ≤ ε := by
  by_contra hc
  push Not at hc
  have hs (n : ℕ) : ∃ m, n ≤ m ∧ ε < gap β (p m) e a (min h (1/(n+1))) := by
    have := hc (min h (1/(n+1))) (lt_min hh (by positivity)) (min_le_left _ _)
    obtain ⟨m, hm, hg⟩ := (frequently_atTop.mp this) n
    exact ⟨m, hm, hg⟩
  choose m hm hg using hs
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have h0 : Tendsto (fun n : ℕ => min h (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := h)).min tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [min_eq_right hh.le] at this
  have hl := tendsto_isotropic (e := e) (T := fun n => T (m n)) (p := fun n => p (m n)) hβ hz h0
    (fun S => hmt.eventually (hp S))
  have hF : Continuous fun σ : SpinConfiguration N => (σ 0).val e ^ 2 - (σ 0).val a ^ 2 :=
    (((EuclideanSpace.proj e).continuous.comp (continuous_spin N 0)).pow 2).sub
      (((EuclideanSpace.proj a).continuous.comp (continuous_spin N 0)).pow 2)
  let F : BoundedContinuousFunction (SpinConfiguration N) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hF⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl) F
  have h2 : (∫ σ, F σ ∂(isotropicState N β).toMeasure) = 0 := isotropic_gap e a
  rw [h2] at h1
  have h3 (n : ℕ) : (∫ σ, F σ ∂(fieldState β (p (m n)) e (min h (1/((n:ℝ)+1)))).toMeasure) =
      gap β (p (m n)) e a (min h (1/(n+1))) := by
    rw [fieldState, integral_periodLaw _ _ F.continuous, integral_fieldLaw_eq_mean]
    simp [F, gap, extendPeriod]
  simp only [h3] at h1
  exact absurd (ge_of_tendsto' h1 fun n => (hg n).le) (not_le.mpr hε)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
