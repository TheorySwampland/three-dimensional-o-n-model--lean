module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Field

/-! A common budget pays four pivot turns and the two readings on the last frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

open Real
open Tent (chip angle)
open scoped ENNReal

def cost (h L C u : ℝ) := fare angle ((chip L)^4) (Join.turn h L) u C

theorem tilt (g : Data f k a b h L) : Join.turn h L ≤ angle/4 := by
  rw [Join.turn,div_le_iff₀ g.size.1]
  unfold angle
  linarith only [pow_le_pow_left₀ g.pos.le g.height.2 2,
    mul_le_mul_of_nonneg_right g.size.2 g.size.1.le,g.size.1]

theorem tip (g : Data f k a b h L) : 10000000*(chip L)^4 ≤ chip L := by
  have hh : chip L ≤ 1/10^6 := by unfold chip; linarith only [g.size.2]
  have hp : 0 ≤ chip L := div_nonneg g.size.1.le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hh 3) hp,hp]

theorem logarithm (hl : L ∈ Ioc (0:ℝ) 1) :
    log (exp 1/(chip L)^4) ≤ 300*log (exp 1/L) := by
  have hp := hl.1
  rw [log_div (exp_pos _).ne' (by unfold chip; positivity),log_exp,
    log_div (exp_pos _).ne' hp.ne',log_exp,chip,log_pow,
    log_div hp.ne' (by norm_num),log_pow]
  norm_num
  linarith only [log_nonpos hp.le hl.2,log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ))]

theorem amount (g : Data f k a b h L) {C u v : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (cost h L C u + cost h L C u) + (ENNReal.ofReal v + ENNReal.ofReal v) +
      (cost h L C u + cost h L C u) ≤ ENNReal.ofReal (price h L C u v) := by
  have hl : L ∈ Ioc (0:ℝ) 1 := ⟨g.size.1,g.size.2.trans (by norm_num)⟩
  have hp := hl.1
  have hd : 0 ≤ h^2/L := by positivity
  have hm : 0 ≤ log (exp 1/L) := by
    rw [log_div (exp_pos _).ne' hp.ne',log_exp]
    linarith only [log_nonpos hp.le hl.2]
  let A := 10^50 * (h^2/L*log (exp 1/L)*C)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : cost h L C u ≤ ENNReal.ofReal (A+u) := by
    rw [cost,fare,← ENNReal.ofReal_mul (by unfold angle Join.turn; positivity),
      ENNReal.ofReal_add ha hu]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [Join.turn,mul_div_assoc (10^8:ℝ) (h^2) L]
    unfold angle A
    linarith only [mul_le_mul_of_nonneg_right (logarithm hl) (mul_nonneg hd hc),
      mul_nonneg (mul_nonneg hd hm) hc]
  have hu' := add_nonneg ha hu
  have hh := add_le_add hb hb
  refine (add_le_add (add_le_add hh (le_refl (ENNReal.ofReal v + ENNReal.ofReal v))) hh).trans ?_
  rw [← ENNReal.ofReal_add hu' hu',← ENNReal.ofReal_add hv hv,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold price A
  linarith only [mul_nonneg (mul_nonneg hd hm) hc,hu,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
