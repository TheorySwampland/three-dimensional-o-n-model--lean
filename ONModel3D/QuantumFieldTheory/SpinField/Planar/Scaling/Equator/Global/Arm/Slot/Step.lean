module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Tail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # From one shell to the two vanishing tip prices

Summing a linear upper bound on shells gives a linear bound on
the combined tip prices. A shell estimate is needed only above a
fixed tangential lattice width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {C D u : ℝ}

theorem sum_le (hs : Submodular S) (hb : SiteBound S b) (hr : 0 < r) (hl : 0 < l)
    (h : ∀ a ∈ Ioc (0:ℝ) l, pair S r a ≤ C*a) :
    total S r l ≤ 2*C*l := by
  let a := fun n : ℕ => l * (1/2:ℝ)^n
  have ha : ∀ n, a n ∈ Ioc (0:ℝ) l := by
    intro n
    exact ⟨by unfold a; positivity,
      mul_le_of_le_one_right hl.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have ht : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul l
  have ht' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun n => (ha n).1⟩
  have he : Tendsto (fun n => total S r (a n) - 2*C*a n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,sub_zero] using
      ((tail hb hr).comp ht').sub (ht.const_mul (2*C))
  apply sub_nonpos.mp
  refine ge_of_tendsto he (.of_forall fun n => ?_)
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [show a (n+1) = a n / 2 by unfold a; rw [pow_succ]; ring]
    linarith only [ih,total_le hs hr (ha n).1,h (a n) (ha n)]

theorem tips (hs : Submodular S) (hb : SiteBound S b) (hC : 0 < C) (hu : 0 < u)
    (h : ∀ r > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) u, pair S r a ≤ C*a) :
    Buffer.Tips S := by
  intro δ hδ
  let l := min δ (min u (δ / (2*C)))
  have hl : 0 < l := by unfold l; positivity
  have hl' : l ≤ u := (min_le_right ..).trans (min_le_left ..)
  have hh : l ≤ δ / (2*C) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨l,hl,min_le_left ..,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (sum_le hs hb hr hl (fun a ha => h r hr a ⟨ha.1,ha.2.trans hl'⟩)).trans
    ((le_div_iff₀' (by positivity : 0 < 2*C)).mp hh)

theorem tips_of_width (hs : Submodular S) (hb : SiteBound S b)
    (hC : 0 < C) (hu : 0 < u)
    (h : ∀ r > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) u, D ≤ a*r → pair S r a ≤ C*a) :
    Buffer.Tips S := by
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0 ∅)
  refine tips hs hb (C := C + 8*b*D^2) (by positivity) (lt_min hu one_pos) ?_
  rintro r hr a ⟨ha,ha'⟩
  obtain ⟨hu',h₁⟩ := le_min_iff.mp ha'
  rw [add_mul]
  rcases le_or_gt D (a*r) with hD|hD
  · exact (h r hr a ⟨ha,hu'⟩ hD).trans (le_add_of_nonneg_right (by positivity))
  refine (le_abs_self _).trans ((pair_bound hb hr ha h₁).trans ?_)
  have hp := pow_le_pow_left₀ (mul_pos ha hr).le hD.le 2
  linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 8*b*a),mul_pos hC ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
