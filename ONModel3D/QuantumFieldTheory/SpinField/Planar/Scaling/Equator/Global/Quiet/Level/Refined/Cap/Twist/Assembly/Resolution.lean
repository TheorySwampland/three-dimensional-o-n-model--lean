module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a single base resolution before the rapidity and
depth. The height condition then puts every angular width and the
physical height inside both uniform estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly

open Set Metric Real Filter
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time

variable {k N n j : ℕ} {ε u t κ a : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {δ i o R : Bool → ℝ}

local notation "p₀" => Fan.radius u 1
local notation "q₀" => Fan.radius u 2
local notation "D₀" => planeNet G.net

structure Resolution (k : ℕ) (l : ℝ) : Prop where
  positive : 0 < k
  broad : 3*l ≤ k
  small : Fan.width k 0 ≤ 1/10000
  fit : l*Fan.width k 0 ≤ 1/8

theorem resolve (hε : 0 < ε) {l : ℝ} (hl : 0 < l) :
    ∃ k, Resolution k l ∧ Fan.width k 0 ≤ ε := by
  let b := min ε (min (1/10000) (1/(8*l)))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max (3*l) (2*π/b))
  obtain ⟨hi,hh⟩ := max_lt_iff.mp hk
  have hp : 0 < (k:ℝ) := lt_trans (by positivity) hi
  have hv : Fan.width k 0 ≤ b := by
    simp only [Fan.width,count,pow_zero,mul_one]
    rw [div_le_iff₀ hp,mul_comm b]
    exact ((div_lt_iff₀ hb).mp hh).le
  obtain ⟨hw,hg⟩ := le_min_iff.mp hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hg
  refine ⟨k,⟨by exact_mod_cast hp,hi.le,h₁,?_⟩,hw⟩
  linarith only [(le_div_iff₀ (by positivity : 0 < 8*l)).mp h₂]

namespace Resolution

variable {l : ℝ} (r : Resolution k l)
include r

theorem width : Fan.width k 0 ≤ 1 := r.small.trans (by norm_num)

theorem size (h : Fan.Height k N (1/16) u) :
    u ∈ Ioc (0:ℝ) (1/8) ∧ u < Fan.width k 0 := by
  have hp := Fan.positive r.positive N
  have hh := Fan.narrower r.positive N
  exact ⟨⟨by linarith only [h.low,hp],by linarith only [h.high,hh,r.width]⟩,
    by linarith only [h.high,hh,hp]⟩

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Assembly
end
