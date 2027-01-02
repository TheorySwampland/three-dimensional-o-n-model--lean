module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the auxiliary width after the cardinality of the observation is fixed. The cost of the gaps then consumes at most one extra power of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow
open Network.Volume (unitVolume unitVolume_pos)
open Real (exp log)

variable {κ : Type} {G : Frame κ} {p : ℕ} {a η : Wide}
    {X : Finset Site} {q : Flow.Sphere}

def gapCost (G : Frame κ) (p : ℕ) := gapRate G.ratio.val * (p * (8*unitVolume))

theorem gapCost_nonneg (G : Frame κ) (p : ℕ) : 0 ≤ gapCost G p :=
  mul_nonneg (gapRate_pos _).le (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) unitVolume_pos.le))

theorem gapCost_mono {k : ℕ} (G : Frame κ) (hk : k ≤ p) : gapCost G k ≤ gapCost G p :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
    (mul_nonneg (by norm_num) unitVolume_pos.le)) (gapRate_pos _).le

theorem light_width (G : Frame κ) (p : ℕ) (ha : 0 < a.val) :
    ∃ η : Wide, 0 < η.val ∧ η.val ≤ 1/10 ∧ η.val ≤ a.val ∧ η.val * gapCost G p ≤ 1 := by
  let c := 1 + gapCost G p
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (gapCost_nonneg ..)
  let d := min a.val (min (1/10) c⁻¹)
  have hd : 0 < d := lt_min ha (lt_min (by norm_num) (inv_pos.mpr hc))
  have hd' : d ≤ a.val := min_le_left ..
  refine ⟨⟨d,hd.le,hd'.trans a.le_one⟩,hd,(min_le_right ..).trans (min_le_left ..),hd',?_⟩
  have hb : d ≤ c⁻¹ := (min_le_right ..).trans (min_le_right ..)
  exact (mul_le_mul_of_nonneg_left (show gapCost G p ≤ c from
    le_add_of_nonneg_left zero_le_one) hd.le).trans ((mul_le_mul_of_nonneg_right hb hc.le).trans_eq
      (inv_mul_cancel₀ hc.ne'))

theorem opening_price (hη : η.val * gapCost G p ≤ 1) (hx : X.card ≤ p)
    (hq : 2 ≤ q.2.val) :
    exp (η.val * entryCharge G X q) ≤ exp 1 * q.2.val := by
  have hh := (mul_le_mul_of_nonneg_left (gapCost_mono G hx) η.nonneg).trans hη
  have hl : 0 ≤ log (q.2.val/2) := Real.log_nonneg ((one_le_div (by norm_num)).mpr hq)
  have he : η.val * entryCharge G X q ≤ 1 + log (q.2.val/2) := by
    calc
      _ = η.val + (η.val * gapCost G X.card) * log (q.2.val/2) := by
        rw [entryCharge,gapCost]
        ring
      _ ≤ _ := add_le_add η.le_one (mul_le_of_le_one_left hl hh)
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_add,Real.exp_log (half_pos q.2.property)]
  exact mul_le_mul_of_nonneg_left (half_le_self q.2.property.le) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
