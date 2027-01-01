module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Homogeneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The finite iteration agrees at every tested order. The
remaining error is controlled by the common contraction and
the Cauchy estimate on the full disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}


variable {M H J : ℕ} {C B D γ L s r : ℝ} {d : Data E F}
    {seed : ι → ℝ → F → E} {step : ℝ → E → E}
    {m m' : ℕ → Bool}

open Metric Translation
variable (p : Scalar.Common M C B D γ L s r d seed step)


variable [CompleteSpace E] [CompleteSpace F] {A : Type} [MeasurableSpace A]

theorem quarter_price (m : ℕ) (hm : 8 ≤ m) :
    ((2:ℝ)^(m/4))⁻¹ ≤ Real.exp (-(Real.log 2/8)*m) := by
  have h : (m:ℝ) ≤ 8*((m/4:ℕ):ℝ) := by exact_mod_cast (by omega : m ≤ 8*(m/4))
  have he : ((2:ℝ)^(m/4))⁻¹ = Real.exp (-(((m/4:ℕ):ℝ)*Real.log 2)) := by
    rw [Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [he,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

theorem weights (S : ℕ → Set Site) (T : ℕ → Tilt A) (a : ℕ → ι) (b : ι)
    (ℓ : Site → A → F →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K) (hℓ : ∀ x u, ‖ℓ x u‖ ≤ K)
    (h₀ : ∀ i, seed i 0 0 = 0) (hz : step 0 0 = 0)
    (he : ∀ x u, ∀ᶠ t in 𝓝 (0:ℝ), ℓ x u (p.input full t b) = ℓ 0 u (p.input full t b))
    (ht : ∀ᶠ m : ℕ in atTop, ∀ x ∈ S m, ∀ u,
      (T m).u x u = p.curve.path.tilt (read (a m) (ℓ x u)) (stop m))
    (hl : ∀ᶠ m : ℕ in atTop, ∀ x ∈ S m,
      ∃ R : Range E F, R.Laws (3*(m/4)) (m/4) d (seed (a m)) (seed b) step ∧
        ∀ u, ∀ z ∈ R.low 0 0, ℓ x u z.1 = ℓ x u z.2) :
    ∀ k, ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ x ∈ S m, ∀ u,
      |jet ((T m).u x u) k - jet (p.curve.path.tilt (read b (ℓ 0 u)) full) k| ≤
        C * Real.exp (-c*m) := by
  have hp := (price_pos C p.curve.path.patch.cost).le
  intro k
  let R := 2*(K*price C L)/(s/2)^k
  have hs := p.positive
  have hr : 0 ≤ R := by unfold R; positivity
  have hg := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨R+1,by positivity,Real.log 2/8,by positivity,?_⟩
  filter_upwards [ht,hl,eventually_ge_atTop 8] with m hh hm hm' x hx u
  obtain ⟨R,hR,hr₀⟩ := hm x hx
  have hd (i : ι) := (read_bound i (ℓ x u)).trans (hℓ x u)
  rw [hh x hx u]
  have ha := p.curve.path.approximate (read (a m) (ℓ x u)) (stop m) le_rfl
    (mul_le_mul_of_nonneg_right (hd (a m)) hp)
  have hb := replace_target (p.curve.path.approximate (read b (ℓ x u)) full le_rfl
    (mul_le_mul_of_nonneg_right (hd b) hp)) (p.curve.path.tilt_smooth _ full)
    (origin_eq p b _ _ (he x u))
  refine (Approximation.compare ha hb hs (n := m/4) ?_).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (quarter_price m hm') (by positivity)
      (add_nonneg hr zero_le_one))
  exact stage_jet p hR h₀ hz (fun j hj => decide_eq_true (show j < m by omega)) _ _ (hr₀ u)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
