module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Price

/-! An exponential lower bound on the survey radius pays both the residual power and the square-root loss from displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Reference Filter Real
open Survey (Index extentBox axis span shell thickness core)
open Contact (Parcel)
open Magnetic.Word.Cross (gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g H j D N L k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {q : Spacing}
local notation "H₀" => thickness 4 j
local notation "B₀" => extentBox m j

open Selection.Observation.Estimate
variable {α β : ℝ}

theorem inverse_scale (hb : 1 < width m) (d : ℕ) :
    ∀ᶠ j : ℕ in atTop, let t := exp (log (width m) / 4 * j)
      (d:ℝ) ≤ t ∧ 20 ≤ t ∧
      t*t ≤ 2 * Nat.sqrt (6*extentBox m j) := by
  have hm : (1:ℝ) < width m := by exact_mod_cast hb
  have hlog := log_pos hm
  have hu := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < log (width m) / 4))
  filter_upwards [hu.eventually_ge_atTop d,hu.eventually_ge_atTop 20] with j hj hd
  refine ⟨hj,hd,le_trans ?_ (sqrt_width m j)⟩
  rw [← exp_add,← Real.sqrt_sq (exp_pos _).le]
  apply Real.sqrt_le_sqrt
  rw [← exp_natCast_mul,← Real.exp_log (zero_lt_one.trans hm),log_exp,← exp_natCast_mul]
  exact le_of_eq (congrArg exp (by push_cast; ring))

theorem powers (ha : 0 < α) (ht : 20 ≤ exp (β*j))
    (hn : exp (β*j) * exp (β*j) * width L ≤ (N:ℝ)) :
    let c := min (β*α) (β/2)
    Single.gain α L N ≤ exp (-c*j) ∧
      √(((10*width L:ℕ):ℝ)/N) ≤ exp (-c*j) := by
  intro c
  have h : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos L)
  have hN : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hL : (L:ℝ) ≤ width L := by exact_mod_cast (by unfold width; omega : L ≤ width L)
  have h₁ : 10*(width L:ℝ)/N ≤ exp (-(β*j)) := by
    rw [exp_neg,div_le_iff₀ hN,le_inv_mul_iff₀ (exp_pos _)]
    refine le_trans ?_ hn
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le) h.le
  constructor
  · have h₂ : (L:ℝ)/N ≤ exp (-(β*j)) :=
      (div_le_div_of_nonneg_right (hL.trans (by linarith)) hN.le).trans h₁
    refine (Real.rpow_le_rpow (by positivity) h₂ ha.le).trans ?_
    rw [← Real.exp_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (min_le_left (β*α) (β/2)) (Nat.cast_nonneg j),
      show c = min (β*α) (β/2) by rfl, show c*(j:ℝ) = min (β*α) (β/2)*j by rfl]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (Real.sqrt_le_sqrt h₁).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.exp_mul,exp_le_exp]
  dsimp only [c]
  linarith only [mul_le_mul_of_nonneg_right (min_le_right (β*α) (β/2)) (Nat.cast_nonneg j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
