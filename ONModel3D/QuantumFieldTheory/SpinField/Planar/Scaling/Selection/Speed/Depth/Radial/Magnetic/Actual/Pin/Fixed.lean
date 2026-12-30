module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Limit
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Positivity

/-! At the center the left boundary error is negligible. Passing
to the limit in the causal sum shows that every unforced pin solves
the stationary low recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Finset Real Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion (Moving delay_summable)
open scoped Topology

variable {X E σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter σ} {K : σ → ℕ} {γ c C δ L : ℝ}
    {V : σ → ℤ → ℕ → E →L[ℝ] E} {U : ℕ → E →L[ℝ] E}
    {J : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}
    (d : Window l K V X)

theorem tilt_pure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : X)
    (γ : ℝ) (n : ℕ) : ‖tilt X E (interval n) γ (x,0)‖ = ‖x‖ := by
  have he : tilt X E (interval n) γ (x,0) = (x,0) := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact smul_zero (discount γ i.val)
  rw [he,Prod.norm_def]
  exact max_eq_left (show ‖(0 : ↥(interval n) → E)‖ ≤ ‖x‖ by simp)

theorem Window.small (hc : 0 < c) :
    ∃ γ ∈ Set.Ioo (0:ℝ) d.ρ, γ < c ∧ exp γ * d.t < 1 := by
  have hp := lt_min d.positive hc
  have ht := (Real.continuous_exp.tendsto 0).mul_const d.t
  rw [Real.exp_zero,one_mul] at ht
  have h : ∀ᶠ γ in 𝓝[>] (0:ℝ), γ < min d.ρ c ∧ exp γ * d.t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds hp).and (ht.eventually_lt_const d.rate.2))
  obtain ⟨γ,hγ,h₁,h₂⟩ := (Eventually.and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))) h).exists
  exact ⟨γ,⟨hγ,h₁.trans_le (min_le_left _ _)⟩,h₁.trans_le (min_le_right _ _),h₂⟩

theorem Window.fixed [l.NeBot] [CompleteSpace E] (hc : 0 < c) (h : Moving l K V U c C)
    (x : X) : d.pin x = ∑' k, U k (d.pin x) := by
  obtain ⟨γ,hγ,hc',ht⟩ := d.small hc
  obtain ⟨B,hB,hb⟩ := d.bound γ hγ
  let a (s : σ) (j : ℤ) := d.solve s j (x,0)
  have ha : ∀ᶠ s in l, ∀ j, ‖a s j‖ ≤ B*‖x‖*discount γ j := by
    filter_upwards [hb] with s hs j
    simpa only [tilt_pure] using (hs (x,0)).1 j
  have hC : 0 ≤ C := by
    obtain ⟨s,hs⟩ := h.bound.exists
    simpa using (norm_nonneg _).trans (hs 0 (by simp) 0)
  have hsum : Tendsto (fun s => ∑ k ∈ range (K s), V s 0 k (a s ((0:ℤ)-1-k))) l
      (𝓝 (∑' k, U k (d.pin x))) := by
    refine Sensor.partial_limit (fun _ => by positivity)
      (delay_summable (C := C*(B*‖x‖)) hγ.1.le hc' 0) h.growing ?_ ?_
    · intro k
      have hu := delay_limit h (fun _ => 0) (fun _ => member.mpr (by simp)) k
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto
        (U k,d.pin x)).comp (hu.prodMk_nhds (d.limit x _))
    filter_upwards [h.bound,ha] with s h₁ h₂ k _
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (h₁ 0 (by simp) k)
      (h₂ ((0:ℤ)-1-k)) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [mul_mul_mul_comm C,← mul_assoc]
    rfl
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (Real.exp_pos γ).le d.rate.1) ht).comp h.growing).const_mul (B*‖x‖)
  rw [mul_zero] at he
  refine sub_eq_zero.mp (tendsto_nhds_unique ((d.limit x 0).sub hsum) (squeeze_zero_norm' ?_ he))
  filter_upwards [hb] with s hs
  have hx := (hs (x,0)).2 0 (member.mpr (by simp))
  rw [input_mem _ (member.mpr (by simp))] at hx
  simp only [Pi.zero_apply,sub_zero,zero_add,Int.toNat_natCast,tilt_pure,discount,Int.natAbs_neg,
    Int.natAbs_natCast] at hx
  rw [mul_comm γ,
    Real.exp_natCast_mul,mul_assoc (B*‖x‖),← mul_pow] at hx
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
