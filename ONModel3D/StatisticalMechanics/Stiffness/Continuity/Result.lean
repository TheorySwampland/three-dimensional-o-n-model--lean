module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Semicontinuity
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Basis
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Phase

/-! Continuity of the stiffness and of the transverse spin amplitude in the
inverse temperature. Both coefficients are upper semicontinuous. Their product
is the squared spontaneous magnetization, which is continuous, so neither can
jump where the magnetization is positive. At zero magnetization the stiffness
vanishes and upper semicontinuity suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {e : Spin N} {ν : ℝ → ProbabilityMeasure (SpinConfiguration N)}

/-- Two upper semicontinuous positive factors of a continuous product are continuous. -/
theorem tendsto_of_upper {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {f₀ g₀ : ℝ} (h0 : 0 < f₀)
    (h0' : 0 < g₀) (hf : ∀ ε, 0 < ε → ∀ᶠ i in l, f i < f₀ + ε)
    (hg : ∀ ε, 0 < ε → ∀ᶠ i in l, g i < g₀ + ε) (hp : ∀ᶠ i in l, 0 < g i)
    (h : Tendsto (fun i => f i * g i) l (𝓝 (f₀ * g₀))) : Tendsto f l (𝓝 f₀) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · let c := max a 0
    have hc : 0 ≤ c := le_max_right _ _
    have hcf : c < f₀ := max_lt ha h0
    let ε := (f₀ - c) * g₀ / (2 * (c + 1))
    have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hcf) h0') (by positivity)
    have hce : c * (g₀ + ε) < f₀ * g₀ := by
      have h1 : (c + 1) * ε = (f₀ - c) * g₀ / 2 := by
        unfold ε
        field_simp
      have h2 := mul_pos (sub_pos.mpr hcf) h0'
      nlinarith
    filter_upwards [hg ε hε,hp,h.eventually_const_lt hce] with i h1 h2 h3
    refine (le_max_left a 0).trans_lt ?_
    refine lt_of_mul_lt_mul_right ?_ h2.le
    exact (mul_le_mul_of_nonneg_left h1.le hc).trans_lt h3
  · filter_upwards [hf (b - f₀) (sub_pos.mpr hb)] with i hi
    linarith

/-- The stiffness is continuous at every positive inverse temperature, and the
transverse spin amplitude is continuous wherever the magnetization is positive. -/
theorem continuousOn_coefficients {i q : Fin N} (he : e.val = EuclideanSpace.single i 1)
    (hν : IsPhaseFamily e ν) {ρ A : ℝ → ℝ}
    (hρ : ∀ β, 0 < β → HasResponse β (ν β) (basicRotation i q) (basicRotation i q) (ρ β))
    (hA : ∀ β, 0 < β → 0 < spontaneousMagnetization N β →
      0 < A β ∧ HasSpinAmplitude (ν β) e (A β))
    (hprod : ∀ β, 0 < β → 0 < spontaneousMagnetization N β →
      ρ β * A β = spontaneousMagnetization N β ^ 2)
    (hzero : ∀ β, 0 < β → spontaneousMagnetization N β = 0 → ρ β = 0) :
    ContinuousOn ρ (Set.Ioi 0) ∧
      ContinuousOn A {β | 0 < β ∧ 0 < spontaneousMagnetization N β} := by
  have hm (β : ℝ) : 0 ≤ spontaneousMagnetization N β := (spontaneousMagnetization_mem_Icc N β).1
  have hpos {β : ℝ} (hβ : 0 < β) (h : 0 < spontaneousMagnetization N β) : 0 < ρ β := by
    refine pos_of_mul_pos_left ?_ (hA β hβ h).1.le
    rw [hprod β hβ h]
    exact pow_pos h 2
  have hnn {β : ℝ} (hβ : 0 < β) : 0 ≤ ρ β := by
    rcases (hm β).eq_or_lt with h | h
    · exact (hzero β hβ h.symm).ge
    · exact (hpos hβ h).le
  have hskew := Ward.basicRotation_skew i q
  have hup {β₀ : ℝ} (hβ : 0 < β₀) {ε : ℝ} (hε : 0 < ε) := response_upper hν hskew hρ hβ (hnn hβ) hε
  let D : Set ℝ := {β | 0 < β ∧ 0 < spontaneousMagnetization N β}
  have hD {β₀ : ℝ} (hd : β₀ ∈ D) : 𝓝[D] β₀ = 𝓝[Set.Ioi 0] β₀ := by
    refine le_antisymm (nhdsWithin_mono _ fun β h => h.1) ?_
    refine nhdsWithin_le_iff.mpr ?_
    filter_upwards [self_mem_nhdsWithin,(continuousOn_all N β₀ hd.1).eventually_const_lt hd.2]
      with β h1 h2
    exact ⟨h1,h2⟩
  have hsq {β₀ : ℝ} (hβ : 0 < β₀) : Tendsto (fun β => spontaneousMagnetization N β ^ 2)
      (𝓝[Set.Ioi 0] β₀) (𝓝 (spontaneousMagnetization N β₀ ^ 2)) :=
    (continuousOn_all N β₀ hβ).pow 2
  have hAup {β₀ : ℝ} (hd : β₀ ∈ D) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ β in 𝓝[D] β₀, A β < A β₀ + ε := by
    by_cases hN : ∃ p : Fin N, p ≠ i
    · obtain ⟨p,hp⟩ := hN
      have ho : ⟪(EuclideanSpace.single p 1 : SpinSpace N),e.val⟫_ℝ = 0 := by
        rw [he,EuclideanSpace.inner_single_left]
        simp [hp]
      exact amplitude_upper hν (u := EuclideanSpace.single p 1) (by simp) ho
        (fun β h1 h2 => (hA β h1 h2).2) hd.1 hd.2 (hA β₀ hd.1 hd.2).1.le hε
    · have hq : q = i := by_contra fun h => hN ⟨q,h⟩
      have h1 := hρ β₀ hd.1
      rw [hq,Generator.basicRotation_self] at h1
      exact absurd (response_zero (hν.reflectionPositive hd.1) h1) (hpos hd.1 hd.2).not_ge
  have hfg {β₀ : ℝ} (hd : β₀ ∈ D) : Tendsto (fun β => ρ β * A β) (𝓝[D] β₀)
      (𝓝 (ρ β₀ * A β₀)) := by
    rw [hprod β₀ hd.1 hd.2]
    refine ((hsq hd.1).mono_left (hD hd).le).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β h
    exact (hprod β h.1 h.2).symm
  have hρup {β₀ : ℝ} (hd : β₀ ∈ D) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ β in 𝓝[D] β₀, ρ β < ρ β₀ + ε := by
    rw [hD hd]
    exact hup hd.1 hε
  have hρ0 {β₀ : ℝ} : ∀ᶠ β in 𝓝[D] β₀, 0 < ρ β := by
    filter_upwards [self_mem_nhdsWithin] with β h
    exact hpos h.1 h.2
  have hA0 {β₀ : ℝ} : ∀ᶠ β in 𝓝[D] β₀, 0 < A β := by
    filter_upwards [self_mem_nhdsWithin] with β h
    exact (hA β h.1 h.2).1
  constructor
  · intro β₀ hβ
    change Tendsto ρ (𝓝[Set.Ioi 0] β₀) (𝓝 (ρ β₀))
    rcases (hm β₀).eq_or_lt with h | h
    · refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
      · rw [hzero β₀ hβ h.symm] at ha
        filter_upwards [self_mem_nhdsWithin] with β h1
        exact ha.trans_le (hnn h1)
      · filter_upwards [hup hβ (sub_pos.mpr hb)] with β h1
        linarith
    · have hd : β₀ ∈ D := ⟨hβ,h⟩
      rw [← hD hd]
      exact tendsto_of_upper (hpos hβ h) (hA β₀ hβ h).1 (hρup hd) (hAup hd) hA0 (hfg hd)
  · intro β₀ hd
    change Tendsto A (𝓝[D] β₀) (𝓝 (A β₀))
    have h := (hfg hd).congr fun β => mul_comm (ρ β) (A β)
    rw [mul_comm (ρ β₀)] at h
    exact tendsto_of_upper (hA β₀ hd.1 hd.2).1 (hpos hd.1 hd.2) (hAup hd) (hρup hd) hρ0 h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
