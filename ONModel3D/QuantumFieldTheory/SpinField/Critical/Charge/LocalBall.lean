module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.SectionVolume
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Rotor
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! One-ball localization for two continuous tests. The same chord and
line law make both unnormalized integrals strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ}
open Multi

namespace Chord

variable (c : Chord E)

theorem density_zero (hs : ∀ x ∈ K, c.project x ∈ Metric.ball 0 1)
    {u : ℝ} (hu : u ∉ Ico (0:ℝ) 1) : c.density K u = 0 := by
  have he : c.fiber K (c.height u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have h := hs (c.combine (c.height u,y)) hy
    rw [c.project_combine,Metric.mem_ball,dist_zero_right] at h
    have hp : 0 < c.radius ^ 2 * 4 * u * (1-u) := by
      rw [← c.norm_param_sq,sub_pos]
      simpa only [one_pow,param] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr h
    rw [mul_assoc] at hp
    have hu' := pos_of_mul_pos_right hp (by positivity)
    apply hu
    rcases mul_pos_iff.mp hu' with h|h
    · exact ⟨h.1.le,sub_pos.mp h.2⟩
    · linarith [h.1,h.2]
  rw [density,width,he,measureReal_empty]

theorem density_sign (hk : Body K) (hs : ∀ x ∈ K, c.project x ∈ Metric.ball 0 1)
    (hf : Continuous f) (hp : 0 < ∫ x in K, f (c.project x)) :
    0 < ∫ u in Ico (0:ℝ) 1, f (c.param u) * c.density K u := by
  rw [c.integral_width hk.compact hf] at hp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hu => by rw [c.density_zero hs hu,mul_zero])]
  let F := fun t => f (c.along t) * c.width K t
  change 0 < ∫ u : ℝ, F (c.radius * (1 - 2*u))
  rw [Measure.integral_comp_mul_left (fun s => F (c.radius * (1-s))) 2,
    integral_sub_left_eq_self (fun s => F (c.radius * s)) volume 1,
    Measure.integral_comp_mul_left F c.radius,smul_eq_mul,smul_eq_mul]
  exact mul_pos (by norm_num) (mul_pos (abs_pos.mpr (inv_ne_zero c.radius_pos.ne')) hp)

theorem density_valid (hk : Body K) (hs : ∀ x ∈ K, c.project x ∈ Metric.ball 0 1)
    (hf : Continuous f) (hp : 0 < ∫ x in K, f (c.project x)) :
    LineWeight (c.density K) := by
  obtain ⟨C,hC⟩ := c.width_bounded hk.compact
  have hc := c.density_concave hk
  refine ⟨fun _ _ => c.width_nonneg _ _,
    (c.width_measurable hk.compact.measurableSet).comp c.continuous_height.measurable,
    ⟨C,fun _ _ => hC _⟩,?_,hc⟩
  by_contra! h
  have hfront : ∀ᵐ x ∂volume, x ∉ frontier (positivePart (c.density K)) := by
    rw [ae_iff]
    simpa using hc.1.addHaar_frontier (volume : Measure ℝ)
  apply (c.density_sign hk hs hf hp).ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico,ae_restrict_of_ae hfront] with u hu hfu
  have hn : ¬0 < c.density K u := fun hpos =>
    hfu ⟨subset_closure (show u ∈ positivePart (c.density K) from ⟨Ico_subset_Icc_self hu,hpos⟩),
      by rw [h]; exact notMem_empty _⟩
  have h0 : c.density K u = 0 := le_antisymm (le_of_not_gt hn) (c.width_nonneg _ _)
  rw [h0,mul_zero]
  rfl

end Chord

theorem localize_ball {ι : Type} [Fintype ι] [Nontrivial (EuclideanSpace ℝ ι)]
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h1 : 0 < ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ ι) 1, f x)
    (h2 : 0 < ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ ι) 1, g x) :
    ∃ (c : Chord (EuclideanSpace ℝ ι)) (w : Profile),
      (0 < ∫ u : unitInterval, f (c.param u.val) ∂lineLaw w) ∧
      (0 < ∫ u : unitInterval, g (c.param u.val) ∂lineLaw w) := by
  obtain ⟨c,K,hk,hs,hp,hq⟩ := project_stage hf hg h1 h2
  let w : Profile := ⟨c.density K,c.density_valid hk hs hf hp⟩
  refine ⟨c,w,?_,?_⟩
  · rw [integral_lineLaw w (fun u => f (c.param u))]
    exact c.density_sign hk hs hf hp
  · rw [integral_lineLaw w (fun u => g (c.param u))]
    exact c.density_sign hk hs hg hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
