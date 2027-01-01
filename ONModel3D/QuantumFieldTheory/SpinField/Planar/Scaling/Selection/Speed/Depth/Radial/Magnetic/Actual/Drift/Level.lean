module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Section
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the clipped comparison at the center to an estimate
for the ordinary translation defect at all bounded displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] [BorelSpace A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

open Update.Clip (Contrast)
open Reverse (Cost)
open Meet (PositiveScale window)
variable {hp : ∀ S x, 0 < entries P S x} {hq : ∀ S x, 0 < entries Q S x}
    {a : ℕ} {y : ℝ}

theorem level (hP : Homogeneous P) (hQ : Homogeneous Q)
    (hr : Contrast hp hq a y) (hD : 1 ≤ D) (hy : D*y ≤ D⁻¹)
    (hv : v ∈ box m) (h : m+n ≤ N) (hf : τ v (box n) ⊆ box N)
    (h₀ : τ 0 (box n) ⊆ box N) (f : Test A n)
    (hc : Cost Q k d y (Ray.clipped P Q hq N-F)) (hk : 2 ≤ k)
    (hy' : 0 ≤ y) (ht : normAt Q (max k 4) f ≤ T) :
    |F (place hf f) - F (place h₀ f)| ≤
      16*(1+((m+n:ℕ):ℝ))^(max a d)*D⁻¹*T := by
  let U := Ray.clipped P Q hq N
  let B : ℝ := (1+((m+n:ℕ):ℝ))^(max a d)
  have hb : 1 ≤ 1+((m+n:ℕ):ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hb' : 0 ≤ B := by unfold B; positivity
  have hd := zero_lt_one.trans_le hD
  have hw := (le_mul_of_one_le_left hy' hD).trans hy
  have h₁ := (normAt_mono _ (le_max_left k 4) f).trans ht
  have h₂ := (normAt_mono _ (le_max_right k 4) f).trans ht
  have hu := (normAt_nonneg ..).trans ht
  have hh : y*(1+((m+n:ℕ):ℝ))^d*normAt Q k f ≤ D⁻¹*B*T :=
    mul_le_mul (mul_le_mul hw (pow_le_pow_right₀ hb (le_max_right ..)) (by positivity)
      (inv_pos.mpr hd).le) h₁ (normAt_nonneg ..) (mul_nonneg (inv_pos.mpr hd).le hb')
  have h₃ := (moved hQ hv h hf f hc (by omega) hq).trans hh
  have h₄ := (moved hQ (origin _) h h₀ f hc (by omega) hq).trans hh
  have h₅ : |U (place hf f) - U (place h₀ f)| ≤ 14*B*D⁻¹*T :=
    (clipped hP hQ hr hd hy hv h hf h₀ f).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb (le_max_left ..)) (by norm_num : (0:ℝ) ≤ 14))
          (inv_pos.mpr hd).le) h₂ (normAt_nonneg ..) (by unfold B; positivity))
  change |(U-F) (place hf f)| ≤ D⁻¹*B*T at h₃
  change |(U-F) (place h₀ f)| ≤ D⁻¹*B*T at h₄
  rw [LinearMap.sub_apply,abs_le] at h₃ h₄
  rw [abs_le] at h₅
  change |F _ - F _| ≤ 16*B*D⁻¹*T
  rw [abs_le]
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

def order (j : ℕ) := 16*j+4

variable {l : Filter ℕ} {z : ℕ → ℝ}

theorem clock (hz : PositiveScale l z) :
    ∀ᶠ s in l, |z s^8| ≤ gain (-1) (length z s) := by
  filter_upwards [hz.pos,hz.window_top.eventually_ge_atTop 2,length_bound hz] with s hp ht hl
  rw [gain,abs_of_pos (pow_pos hp _),← Real.log_le_iff_le_exp (pow_pos hp _),Real.log_pow]
  unfold window at ht hl
  norm_num
  linarith

theorem level_price (hz : PositiveScale l z) (j : ℕ) :
    ∀ᶠ s in l, gain j (length z s)*z s^(order j) ≤ (gain j (length z s))⁻¹ := by
  filter_upwards [hz.pos,hz.zero.eventually_le_const one_pos,clock hz] with s hp ht hh
  rw [abs_of_pos (pow_pos hp _)] at hh
  have he : z s^(order j) ≤ gain (-1) (length z s)^(2*j) := by
    refine le_trans ?_ (pow_le_pow_left₀ (pow_pos hp _).le hh _)
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hp.le ht (by unfold order; omega)
  refine (mul_le_mul_of_nonneg_left he (Offset.gain_pos ..).le).trans_eq ?_
  rw [gain_pow,← gain_add,gain,gain,← Real.exp_neg]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
