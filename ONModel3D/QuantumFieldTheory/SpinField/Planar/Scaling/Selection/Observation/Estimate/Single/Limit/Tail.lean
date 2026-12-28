module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Limit.Adjacent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Annulus

/-! Summation over successively doubled walls gives a common
coefficient and the uniform rate of approach to it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Filter Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin)

variable {ν : State} {α C H W : ℝ} {l R S : ℕ} {X : Fin 2 → Observable}

def total (α C H : ℝ) := variation C H / (1 - (1/2:ℝ)^α)

theorem total_pos (hα : 0 < α) (hC : 0 < C) (hH : 0 < H) : 0 < total α C H :=
  div_pos (by unfold variation; positivity)
    (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα))

theorem tail (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hl : 1 ≤ l) (hf : IsBoundedObservable (X 0))
    (hs : DependsOn (X 0) (box l : Set Site))
    {b : ℕ → ℝ} (hb : ∀ R, l ≤ R → Fit ν α X l R (b R) W)
    (hR : l ≤ R) (hS : R ≤ S) :
    |b R-b S| * leg ν l ≤ total α C H * W * gain α l R := by
  suffices ∀ n R : ℕ, S-R = n → l ≤ R → R ≤ S →
      |b R-b S| * leg ν l ≤ total α C H * W * gain α l R from this _ R rfl hR hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hn hr h
    have hx := hb R hr
    rcases le_or_gt S (2*R) with hd|hd
    · have hC := a.constant_pos
      have hv : variation C H ≤ total α C H := by
        rw [total,le_div_iff₀ (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) a.pos))]
        exact mul_le_of_le_one_right (by unfold variation; positivity)
          (sub_le_self _ (by positivity))
      have hw := (mul_nonneg (abs_nonneg _) (leg_pos a.free _).le).trans hx.1
      exact (adjacent a hH hp hl hr h hd hf hs hx (hb S (hr.trans h))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hw)
          (gain_pos α hl (hl.trans hr)).le)
    have h₂ : l ≤ 2*R := by omega
    have hu := adjacent a hH hp hl hr (by omega : R ≤ 2*R) le_rfl hf hs hx (hb _ h₂)
    have hw := ih _ (by omega : S-2*R < n) (2*R) rfl h₂ hd.le
    refine (mul_le_mul_of_nonneg_right (abs_sub_le (b R) (b (2*R)) (b S))
      (leg_pos a.free l).le).trans ?_
    rw [add_mul]
    refine (add_le_add hu hw).trans_eq ?_
    rw [total,div_mul_eq_mul_div,gain,gain,Nat.cast_mul,Nat.cast_ofNat]
    exact IntegerCharge.Exponent.Fusion.Quad.absorb a.pos (Nat.cast_pos.mpr (hl.trans hr))
      (Nat.cast_nonneg _)


theorem coefficient_limit (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hl : 1 ≤ l) (hf : IsBoundedObservable (X 0))
    (hs : DependsOn (X 0) (box l : Set Site))
    (hu : ∀ R, l ≤ R → ∃ b, Fit ν α X l R b W) :
    ∃ c : ℝ, |c| * leg ν l ≤ W ∧ ∀ R, l ≤ R → ∃ b, Fit ν α X l R b W ∧
      |b-c| * leg ν l ≤ total α C H * W * gain α l R := by
  choose b hb using fun R => hu (max l R) (le_max_left ..)
  have hv : ∀ R, l ≤ R → Fit ν α X l R (b R) W := by
    intro R hR
    simpa only [max_eq_right hR] using hb R
  have hx (R) : b R ∈ Set.Icc (-(W / leg ν l)) (W / leg ν l) :=
    abs_le.mp ((le_div_iff₀ (leg_pos a.free l)).mpr (hb R).1)
  obtain ⟨c,hc,v,hv',ht⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨c,(le_div_iff₀ (leg_pos a.free l)).mp (abs_le.mpr hc),fun R hR =>
    ⟨b R,hv R hR,?_⟩⟩
  refine le_of_tendsto (((tendsto_const_nhds (x := b R)).sub ht).abs.mul_const (leg ν l)) ?_
  filter_upwards [hv'.tendsto_atTop.eventually_ge_atTop R] with i hi
  exact tail a hH hp hl hf hs hv hR hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
