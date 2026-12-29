module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Terminal

/-! # The terminal plane for the three normalizations

Each peak pays for a positive norm on this plane. At fixed points,
only one vanishing two-point test remains. At a moving step, the same
plane gives the amplitude in unit coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory Curvature
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β ν r K A ε : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}


variable {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
  {γ : ℝ} {E : Correction Y F O m (signal V) t₀} {w : Cutoff}

variable (h : Table V T α κ ξ t₀ K) (hμ : IsFreeBoundaryState betaChi μ)
    (hc : Current.BoundedTwist)
include h hμ hc

/-- A fixed-law limit needs only the unnormalized reflected two-point
reading at the same radius as the observed signal. -/
theorem Table.stationary (hm : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
      Tendsto (fun i => Shell.mirror μ (T.X (t i)) (terminal (t i))) atTop (𝓝 0)) :
    Signal Y F (signal V) t₀ K := by
  have hK := (signal_nonneg V t₀).trans (h.cap t₀ le_rfl)
  refine ⟨fun s _ => signal_nonneg V s,h.cap,?_⟩
  intro t ht P hP hY
  apply tendsto_order.mpr
  constructor
  · intro y hy
    exact Eventually.of_forall fun _ => hy.trans_le (signal_nonneg ..)
  intro ε hε
  obtain ⟨C,hC,hu⟩ := h.terminal_control hμ hc
    (show 0 < ε / 2 / (K+1) by positivity)
  have hb := (hm t ht P hP hY).const_mul C
  rw [mul_zero] at hb
  filter_upwards [ht.eventually (hu _ (half_pos h.power) (half_lt_self h.power)),
    ht.eventually_ge_atTop 0,hb.eventually_lt_const (half_pos hε)] with i hi ht₀ hm'
  have hh := hi 1 (K+1) one_pos le_rfl
    ((Speed.exponential_le zero_le_one (fun _ _ => signal_nonneg ..) h.cap _).trans
      (by linarith only [hK]))
    ((Speed.error_le_one ht₀ _).trans (le_add_of_nonneg_left hK))
  rw [div_mul_cancel₀ _ (by positivity)] at hh
  change signal V (t i) < ε
  linarith only [hh,hm']

/-- At true peaks the reflected vector at physical radius one has
mass bounded away from zero, uniformly in the rate. -/
theorem Table.peak_unit (hβ : 0 < β) (hβξ : β < ξ) :
    ∃ c > (0:ℝ), ∀ᶠ t in atTop, ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      exponential (signal V) t₀ ν t ≤ 2 * signal V t → error β t ≤ signal V t →
      c ≤ Shell.mirror μ (T.X t) (terminal t) / signal V t := by
  obtain ⟨C,hC,hu⟩ := h.terminal_control hμ hc (half_pos one_pos)
  refine ⟨1/(2*C),by positivity,?_⟩
  filter_upwards [hu β hβ hβξ] with t ht ν hν hu hp he
  rw [le_div_iff₀ ((Speed.error_pos _ _).trans_le he),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith only [ht ν _ hν hu hp he]

/-- Unit-distance estimate with the full sampled amplitude. A single
limiting upper bound at this distance replaces all running-radius
conditions and a radial measure at rate zero. -/
theorem Table.physical {H : Identity E w γ} (hβξ : E.β < ξ) {θ : ℝ} (hθ : 0 < θ)
    (hm : ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
      Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
      ∀ P ∈ F, Tendsto (fun i => Y (x i).j) atTop (𝓝 P) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
        9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
        (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun i => H.quotient (x (k i)) t s)
          atTop (𝓝 (response I d s))) ∧
        ∀ ε > 0, ∀ᶠ i in atTop, Shell.mirror μ (T.X (x (k i)).j) (terminal (x (k i)).j) ≤
          (B + ε) * Sample.size E (x (k i))) :
    ∃ C > (0 : ℝ), Physical H θ C := by
  obtain ⟨C,hC,hu⟩ := h.terminal_control hμ hc (show 0 < θ/4 by positivity)
  refine ⟨C,hC,?_⟩
  intro x hx ht hν P hp hY
  obtain ⟨k,hk,U,B,d,I,hB,hi,hq,hl⟩ := hm x hx ht hν P hp hY
  refine ⟨k,hk,U,B,d,I,hB,hi,hq,?_⟩
  have hj : Tendsto (fun i => ((x i).j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hx i).depth_le) ht
  filter_upwards [(hj.comp hk.tendsto_atTop).eventually (hu _ E.power hβξ),
      hl (θ / (4*C)) (by positivity)] with i ht' hl'
  let z := x (k i)
  have hz : Sample.Valid E z := hx _
  have he : error E.β z.j ≤ Sample.size E z :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans
      (le_add_of_nonneg_left (Speed.exponential_nonneg hz.1.1.le E.nonneg E.bound _))
  have hp' : exponential (signal V) t₀ z.ν z.j ≤ 2 * Sample.size E z :=
    (le_add_of_nonneg_right (sigma_pos _ _ _ _ _).le).trans
      (le_mul_of_one_le_left hz.size_pos.le one_le_two)
  have hc' : C * (θ / (4*C)) = θ / 4 := by field_simp
  apply (div_le_iff₀ hz.size_pos).mpr
  have hv := ht' _ _ hz.1.1 hz.2.1 hp' he
  simp only [Function.comp_apply] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hl' hC.le,
    congrArg (· * Sample.size E (x (k i))) hc']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
