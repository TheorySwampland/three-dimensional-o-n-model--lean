module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Velocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The transport of a finite source in infinite volume for smooth local functions of
the environment, as the limit of the transport in free regions,
continuity/scalar-variance/transport.md (3) and potential.md, section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ExternalField (freeLaw)
open Frozen (IsSelectedState)
open Mark (Axes)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β H h : ℝ} {e f : Spin N} {E : Axes N}
  {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l : Filter (ℝ × Finset Site)} {Λ S Q : Finset Site} {d : Site → ℝ} {x : Site}
  {G : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}

/-- The difference of the two coordinates of a source. -/
def difference (E : Axes N) (Q : Finset Site) (d : Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ y ∈ Q, d y * ⟪E.q - E.p, (σ y).val⟫_ℝ

theorem continuous_difference (E : Axes N) (Q : Finset Site) (d : Site → ℝ) :
    Continuous (difference E Q d) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_coordinate_at (E.q - E.p) y)

theorem abs_difference_le (E : Axes N) (Q : Finset Site) (d : Site → ℝ) (σ : SpinConfiguration N) :
    |difference E Q d σ| ≤ 2 * ∑ y ∈ Q, |d y| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_eq_of_mem_sphere, mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [E.norm_p, E.norm_q, one_add_one_eq_two]

/-- The transport in a free region, read at the sites of the test function. -/
theorem freeVelocity_transport (hh : 0 < h * ⟪e.val, E.p⟫_ℝ)
    (heq : ⟪e.val, E.p⟫_ℝ = ⟪e.val, E.q⟫_ℝ) (hG : IsSmooth E S G D) (hQ : Q ⊆ Λ) (hS : S ⊆ Λ)
    (d : Site → ℝ) :
    ∫ σ, G (cover E σ) * difference E Q d σ ∂(freeLaw β e h Λ).toMeasure =
      ∑ x ∈ S, ∫ σ, freeVelocity β (along e h E.p) E Q d Λ x σ * D x (cover E σ)
        ∂(freeLaw β e h Λ).toMeasure := by
  have h1 := free_transport (β := β) (Λ := Λ) hh heq hG (confine Q d)
  rw [← integral_finsetSum]
  · refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) (h1.trans
      (integral_congr_ae (.of_forall fun σ => ?_)))
    · have h2 := sum_confine hQ (fun y => ⟪E.q - E.p, (σ y).val⟫_ℝ) d
      simp only [mul_comm _ (confine _ _ _), mul_comm _ (d _)] at h2
      exact congrArg (G (cover E σ) * ·) h2.symm
    · have h2 (i : ↥Λ) := (congrArg (· * D i (cover E σ)) (freeVelocity_in β (along e h E.p) E Q d i σ))
      simp only at h2 ⊢
      refine (Finset.sum_congr rfl fun i _ => (h2 i).symm).trans ?_
      rw [Finset.sum_coe_sort Λ fun x => freeVelocity β (along e h E.p) E Q d Λ x σ * D x (cover E σ)]
      refine (Finset.sum_subset hS fun x _ hx => ?_).symm
      rw [hG.outside x hx, mul_zero]
  · exact fun x _ => integrable_spin ((continuous_freeVelocity β _ E Q d Λ x).mul
      (continuous_comp_cover (hG.continuous_deriv x)))

/-- The transport of a finite source in a selected state. -/
theorem smooth_transport (hN : 2 ≤ N.val) (hν : IsSelectedState β e H ν) (hβ : 0 < β)
    (hp : 0 < ⟪e.val, E.p⟫_ℝ) (heq : ⟪e.val, E.p⟫_ℝ = ⟪e.val, E.q⟫_ℝ)
    (hG : IsSmooth E S G D) (Q : Finset Site) (d : Site → ℝ) :
    ∑ x ∈ S, ∫ σ, velocity β (along e H E.p) E Q d x σ * D x (cover E σ) ∂ν.toMeasure =
      ∫ σ, G (cover E σ) * difference E Q d σ ∂ν.toMeasure := by
  obtain ⟨l, hl⟩ := exists_isApproach hN hβ hν
  have := hl.neBot
  have hf : ⟪e.val, E.tilt (Real.pi / 4)⟫_ℝ = 0 := by
    rw [real_inner_comm, E.tilt_inner, Real.cos_pi_div_four, Real.sin_pi_div_four,
      real_inner_comm, heq, real_inner_comm]
    ring
  let f : Spin N := ⟨E.tilt (Real.pi / 4), mem_sphere_zero_iff_norm.mpr (E.norm_tilt _)⟩
  have h1 (x : Site) := ((near_velocity (f := f) hN hν hβ hl hp.le heq hf Q d x).mul_continuous
    ⟨_, continuous_comp_cover (hG.continuous_deriv x)⟩).tendsto hl.law
  have h2 := tendsto_map hl.law ⟨fun σ => G (cover E σ) * difference E Q d σ,
    (continuous_comp_cover hG.continuous).mul (continuous_difference E Q d)⟩
  refine tendsto_nhds_unique (tendsto_finsetSum S fun x _ => h1 x) (h2.congr' ?_)
  filter_upwards [hl.positive, hl.contains Q, hl.contains S] with p h3 h4 h5
  exact freeVelocity_transport (mul_pos h3 hp) heq hG h4 h5 d

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
