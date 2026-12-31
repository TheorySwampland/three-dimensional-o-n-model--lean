module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common parameter disk for all finite experiments, independent
of the size of the deletion region. In the homogeneous case the
weight comparison holds on the entire disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Reference Reflect.Readout Metric Translation

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

variable {A : Type} [MeasurableSpace A] {K : ℝ}
    {f : Family M C b D γ L s r curve start advance}

theorem small_disk (K : ℝ) (hs : 0 < s) :
    ∃ δ > (0:ℝ), δ ≤ s ∧ K*δ ≤ Real.log (3/2) := by
  have ht : Tendsto (fun x : ℝ => K*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul K)
  have hu : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hu.and ((((eventually_lt_nhds hs).mono fun _ hx => hx.le).filter_mono nhdsWithin_le_nhds).and
    (ht.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ) < 3/2))))).exists

namespace Observation

variable [CompleteSpace U] (w : Observation f A K)

theorem disk (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ s)
    (hp : K*price C L*δ ≤ Real.log (3/2)) (m : ℕ → Bool) :
    (w.trial m).Disk δ (K*price C L) :=
  ⟨hδ,mul_nonneg hK (price_pos _ f.patch.cost).le,hp,
    fun x a => (f.tilt_smooth (w.read x a) m).mono (ball_subset_ball hs),
    fun x a _ ht => w.bound_trial m x a (ball_subset_ball hs ht)⟩

theorem uniform (W : ℕ → Observation f A K) (hK : 0 ≤ K) :
    ∃ δ R, ∀ m, ((W m).trial (stop m)).Disk δ R := by
  obtain ⟨δ,hδ,hs,hp⟩ := small_disk (K * price C L) f.patch.positive
  exact ⟨δ,_,fun m => (W m).disk hK hδ hs hp _⟩

theorem homogeneous (W : ℕ → Observation f A K) (ℓ : A → U →L[ℂ] ℂ) (hK : 0 ≤ K)
    (ha : ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m → ∀ x ∈ Translation.window n, ∀ a, (W m).read x a = ℓ a) :
    ∃ v : A → ℂ → ℂ, ∃ u > (0:ℝ), ∃ R ≥ (0:ℝ),
      (∀ a, DifferentiableOn ℂ (v a) (ball 0 u)) ∧
      ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m → ∀ x ∈ Translation.window n, ∀ a,
        ∀ t ∈ ball (0:ℂ) u, ‖((W m).trial (stop m)).u x a t - v a t‖ ≤ R*(1/2)^m := by
  have hc := price_pos C f.patch.cost
  refine ⟨fun a => f.tilt (ℓ a) full,s,f.patch.positive,2*K*price C L,by positivity,
    fun a => f.tilt_smooth _ _,?_⟩
  filter_upwards [ha] with m hm n hn x hx a t ht
  change ‖f.tilt ((W m).read x a) (stop m) t - f.tilt (ℓ a) full t‖ ≤ _
  rw [← hm n hn x hx a]
  exact (f.tilt_error _ ht m).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((W m).bound x a)
      (by norm_num : (0:ℝ) ≤ 2)) hc.le) (by positivity))

end Observation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
