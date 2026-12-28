module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed-curvature limit of the exchange term, the two source
asymptotics of the pairing, and the physical gradient estimate imply
the moving-rate step limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Filter Real Set MeasureTheory
open scoped Topology

private theorem controlled_affine {C x : ℝ} {f : ℝ → ℝ} (h : Controlled C x f)
    {s : ℝ} (hs : s ∈ Icc (exp (-x)) (exp x)) : |f s| ≤ 3 * C + C * s := by
  obtain ⟨a, b, he⟩ := h
  have hp := (exp_pos _).trans_le hs.1
  rcases le_total s 1 with h₁ | h₁
  · have hp' := Real.rpow_le_one hp.le h₁ (by norm_num : (0 : ℝ) ≤ 7 / 4)
    have hl := (he.small s ⟨hs.1, h₁⟩).trans (mul_le_of_le_one_right he.nonneg hp')
    have hb : |b * s| ≤ C * s := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right he.linear hp.le
    have ht := abs_add_le (f s - (a + b * s)) (a + b * s)
    rw [sub_add_cancel] at ht
    linarith only [he.nonneg, he.constant, hl, hb, ht, abs_add_le a (b * s)]
  · exact (he.large s ⟨h₁, hs.2⟩).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) he.nonneg))

/-- Ordinary upper-end integrability follows from the estimates on the
moving intervals. It does not require an asymptotic formula for a
derivative of the limiting spherical pairing. -/
theorem density_integrable {C : ℝ} {x : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hx : Tendsto x atTop atTop) (h : ∀ᶠ n in atTop, Controlled C (x n) (f n))
    (hf : ∀ s > 0, Tendsto (fun n => f n s) atTop (𝓝 (g s))) :
    ∀ c > 0, IntegrableOn (density g) (Ioi c) := by
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hm : AEStronglyMeasurable g (volume.restrict (Ioi c)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => f (n + N)) ?_ ?_
    · intro n
      obtain ⟨_, _, he⟩ := hN (n + N) (Nat.le_add_left _ _)
      exact he.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hf s (hc.trans hs)).comp (tendsto_add_atTop_nat N)
  refine (integral_affine hc (3 * C) C).1.mono'
    (hm.mul (measurable_id.pow_const (-(5 / 2) : ℝ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := hc.trans hs
  rw [density, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hp _).le
  refine le_of_tendsto (hf s hp).abs ?_
  filter_upwards [h, (tendsto_exp_atTop.comp hx).eventually_ge_atTop s,
    (tendsto_exp_neg_atTop_nhds_zero.comp hx).eventually (ge_mem_nhds hp)] with n hn h₁ h₂
  exact controlled_affine hn ⟨h₂, h₁⟩

/-- The zero-source value and a single divergent large-source power.
The large-source leading coefficient is arbitrary. -/
structure Pairing (I : ℝ → ℝ) (d U : ℝ) : Prop where
  pos : 0 < d
  diff : ∀ T > 0, DifferentiableAt ℝ I T
  zero : Tendsto I (𝓝[>] 0) (𝓝 (π ^ 2 / 6 * U ^ 2))
  large : ∃ c, Tendsto (fun T : ℝ => I T - c * T ^ (1 / d)) atTop (𝓝 0)

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ θ C γ : ℝ} {E : Correction Y F O m b t₀} {w : Cutoff}

/-- Remaining physical input is local at every fixed curvature. The
Taylor coefficients at moving endpoints need not have known limits. -/
def Physical (H : Identity E w γ) (θ C : ℝ) : Prop :=
  ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
    Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
    ∀ P ∈ F, Tendsto (fun i => Y (x i).j) atTop (𝓝 P) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U V d : ℝ) (I : ℝ → ℝ),
      9 * V ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun i => H.quotient (x (k i)) t s)
        atTop (𝓝 (response I d s))) ∧
      ∀ᶠ i in atTop, b (x (k i)).j / Sample.size E (x (k i)) ≤ θ / 2 + C * V

theorem Physical.stepLimit {H : Identity E w γ} (h : Physical H θ C) : StepLimit E θ C := by
  intro x hx ht hν P hP hY
  obtain ⟨k, hk, U, V, d, I, hu, hi, hf, hb⟩ := h x hx ht hν P hP hY
  have ht' := ht.comp hk.tendsto_atTop
  have hν' := hν.comp hk.tendsto_atTop
  have hx' (i : ℕ) : Sample.Valid E ((x ∘ k) i) := hx _
  refine ⟨k, hk, U, V, hu, H.normalized hx' ht' hν' hf ?_, hb⟩
  obtain ⟨c, hc⟩ := hi.large
  apply response_hasPart hi.pos hi.diff _ hi.zero hc
  have hs := H.controlled hx' ht' hν'
  exact density_integrable ((tendsto_atStep hx' ht').const_mul_atTop H.rate)
    (hs.mono fun _ hn => hn 1 ⟨one_pos, le_rfl⟩) (hf 1 ⟨one_pos, le_rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
