module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Move the spin mollifier onto the applied source. A hole of
twice the chosen width leaves that width free after convolution.
Moving test limits are preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
open Source.Insertion (kernel_integrable kernel_unit kernel_nonneg kernel_measurable)

variable {δ ρ ε R M : ℝ} {f : Point 2 → ℝ} {m : ℕ} {z : Config 2 m}

def spread (ρ : ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  ∫ y, kernel ρ y * f (x+y)

theorem spread_measurable (ρ : ℝ) (hf : Measurable f) : Measurable (spread ρ f) := by
  have hm : Measurable (fun p : Point 2 × Point 2 => kernel ρ p.2 * f (p.1 + p.2)) :=
    ((kernel_measurable _).comp measurable_snd).mul (hf.comp measurable_add)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem spread_close (hρ : 0 < ρ) (hf : Measurable f) (x : Point 2) (c : ℝ)
    (he : ∀ y, ‖y‖ < ρ → |f (x+y) - c| ≤ ε) : |spread ρ f x - c| ≤ ε := by
  let g (y) := kernel ρ y * (f (x+y) - c)
  have hp : ∀ᵐ y ∂volume, ‖g y‖ ≤ kernel ρ y * ε := by
    filter_upwards with y
    by_cases hy : ‖y‖ < ρ
    · unfold g
      rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg hρ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (he _ hy) (kernel_nonneg hρ _)
    simp [g, kernel_zero hρ (le_of_not_gt hy)]
  have hm : Measurable g :=
    (kernel_measurable _).mul ((hf.comp (measurable_const.add measurable_id)).sub_const c)
  have hk := kernel_integrable hρ
  have hi := (hk.mul_const ε).mono' hm.aestronglyMeasurable hp
  have eq := integral_add hi (hk.mul_const c)
  simp only [g, ← mul_add, sub_add_cancel, integral_mul_const, kernel_unit hρ, one_mul] at eq
  rw [spread, eq, add_sub_cancel_right, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (hk.mul_const ε) hp).trans_eq
    (by rw [integral_mul_const, kernel_unit hρ, one_mul])

theorem spread_active (hρ : 0 < ρ) {x : Point 2} (hx : spread ρ f x ≠ 0) :
    ∃ y, ‖y‖ < ρ ∧ f (x+y) ≠ 0 := by
  by_contra! hh
  apply hx
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  change kernel ρ y * f (x+y) = 0
  rcases lt_or_ge ‖y‖ ρ with hy|hy
  · rw [hh y hy, mul_zero]
  rw [kernel_zero hρ hy, zero_mul]

theorem Holes.smoothed (h : Holes (2*δ) R M z f) (hρ : 0 < ρ) (hr : ρ ≤ δ) :
    Holes δ (R+1) M z (spread ρ f) := by
  have hd := hρ.trans_le hr
  have hv : δ ≤ 1 := by linarith only [hd,h.size.2]
  refine ⟨⟨hd, hv⟩, h.positive, fun _ _ hij => le_trans (by linarith only [hd])
    (h.fixed hij), ?_, ?_, spread_measurable _ h.measurable, ?_⟩
  · intro i x hx
    obtain ⟨y, hy, hne⟩ := spread_active hρ hx
    have he := (h.away i _ hne).trans (dist_triangle _ x _)
    rw [dist_comm x (x+y), dist_eq_norm (x+y), add_sub_cancel_left] at he
    linarith only [he,hy,hr]
  · intro x hx
    obtain ⟨y, hy, hne⟩ := spread_active hρ hx
    have he := Metric.mem_closedBall.mp (h.support _ hne)
    apply Metric.mem_closedBall.mpr
    have ha := dist_triangle x (x+y) 0
    rw [dist_comm x (x+y), dist_eq_norm (x+y), add_sub_cancel_left] at ha
    linarith only [he,ha,hy,hr,hv]
  intro x
  rw [← sub_zero (spread ρ f x)]
  exact spread_close hρ h.measurable _ _ (fun y _ => by rw [sub_zero]; exact h.bound _)

theorem tracks.spread_limit {u : Ultrafilter ℕ} {g : ℕ → Point 2 → ℝ} {r : ℕ → ℝ}
    (h : tracks u g f) (hu : (u : Filter ℕ) ≤ atTop)
    (hm : ∀ᶠ i in u, Measurable (g i)) (hp : ∀ᶠ i in u, 0 < r i)
    (hr : Tendsto r u (𝓝 0)) : tracks u (fun i => spread (r i) (g i)) f := by
  have hv : Lattice.Varying u univ g f := fun x _ y hy => h _ _ (hy.mono_right nhdsWithin_le_nhds)
  intro x y hy
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d, hd, ha⟩ := hv.around hu (half_pos hε) (mem_univ x)
  filter_upwards [ha, hm, hp, hr.eventually_lt_const (half_pos hd),
    Metric.tendsto_nhds.mp hy _ (half_pos hd)] with i hi hi' hp' hr' hy'
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (spread_close hp' hi' _ _ ?_) (half_lt_self hε)
  intro w hw
  rw [← Real.dist_eq]
  refine (hi _ (mem_univ _) ?_).le
  have he := dist_triangle (y i+w) (y i) x
  rw [dist_eq_norm (y i+w) (y i), add_sub_cancel_left] at he
  linarith only [he, hw, hr', hy']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
