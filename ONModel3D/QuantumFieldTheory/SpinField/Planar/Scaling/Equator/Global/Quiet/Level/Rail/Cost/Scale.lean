module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Bill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A common scale for all subbands. Split the price into the
coefficient of the horizontal motion and the coefficient of
the right-curvature shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Real Set Filter Wing
open Loop.Pressure (radius Arc)
open scoped Topology

def output (A C m l q w : ℝ) :=
  (2*128*512*10^6/l)*(exterior A m w)*(q/w^2) + 560*interior C m w/q

def constant (A C l : ℝ) := (2*128*512*10^6/l)*(1000*A) + 560*1000*C

variable {A C m l d q w u : ℝ}

theorem amount_eq (hl : 0 < l) (hw : 0 < w) (hq : 0 < q) :
    amount (exterior A m w) (interior C m w) l (Band.duration w d q) (Band.drift d q) +
      amount (exterior A m w) (interior C m w) l (Band.duration w d q) (Band.drift d q) =
      d * output A C m l q w := by
  unfold amount feeCost Band.duration Band.drift output
  field_simp
  ring

theorem choose_radius (hu : 0 < u) :
    ∃ r ∈ Ioc (0:ℝ) 1, r ≤ u ∧ ∀ q ∈ Ioc (0:ℝ) r,
      radius q ∈ Ioc (0:ℝ) u ∧ 1024*q ≤ radius q := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hz.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 24/25))
  have hs := hz.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/25))
  rw [zero_rpow (by norm_num : (24/25:ℝ) ≠ 0)] at ht
  rw [zero_rpow (by norm_num : (1/25:ℝ) ≠ 0)] at hs
  obtain ⟨r,hp,h₀,h₁,h₂,h₃⟩ := (show ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r ≤ 1 ∧ r ≤ u ∧ r^(24/25:ℝ) ≤ u ∧ r^(1/25:ℝ) ≤ 1/1024 from by
    filter_upwards [self_mem_nhdsWithin,hz.eventually_le_const zero_lt_one,
      hz.eventually_le_const hu,ht.eventually_le_const hu,
      hs.eventually_le_const (by norm_num : (0:ℝ) < 1/1024)]
      with r a b c e f using ⟨a,b,c,e,f⟩).exists
  refine ⟨r,⟨hp,h₀⟩,h₁,fun q hq => ?_⟩
  have h₄ := ((rpow_le_rpow hq.1.le hq.2 (by norm_num : (0:ℝ) ≤ 1/25)).trans h₃)
  have h₅ : 0 < radius q := rpow_pos_of_pos hq.1 _
  refine ⟨⟨h₅,(rpow_le_rpow hq.1.le hq.2 (by norm_num)).trans h₂⟩,?_⟩
  have hi := mul_le_mul_of_nonneg_right h₄ h₅.le
  unfold radius at hi
  rw [← rpow_add hq.1,show (1/25:ℝ)+24/25 = 1 by norm_num,rpow_one] at hi
  unfold radius
  linarith only [hi]

theorem constant_nonneg (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 0 < l) :
    0 ≤ constant A C l := by unfold constant; positivity

theorem exterior_loss (hm : 1 ≤ m) (ha : 0 ≤ A) (hw : w ∈ Ioc (0:ℝ) (1/100)) :
    exterior A m w ≤ A*loss m*(w*log (exp 1/w)) := by
  have he := weight_pos (show w ∈ Ioc (0:ℝ) 1 from ⟨hw.1,hw.2.trans (by norm_num)⟩)
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg ha
    (by unfold factor; positivity))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_le hm) ha) he.le)

theorem interior_loss (hm : 1 ≤ m) (hc : 0 ≤ C) (hw : w ∈ Ioc (0:ℝ) (1/100)) :
    interior C m w ≤ C*loss m*(32*w^(11/10:ℝ)*log (exp 1/w)) := by
  have hh := (weight_pos (short_mem hw)).le
  have hi := hh.trans (short_weight hw)
  exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (short_weight hw))
    (mul_nonneg hc (by unfold factor; positivity))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_le hm) hc) hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
