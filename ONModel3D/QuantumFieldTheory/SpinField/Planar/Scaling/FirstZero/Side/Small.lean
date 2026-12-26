module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Small.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Small.Ball
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Increment
import Mathlib.MeasureTheory.Integral.Prod

/-! The potential of a dominated window with vanishing mass is small
uniformly in the source location. Every nonnegative source of unit
mass therefore reads a small covariance, with the same threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {μ : FieldLaw 2} {Δ : ℝ}

theorem potential_small (hd : 0 < Δ) (hd' : Δ < 3/2) {g : RealTest} (hg : Window g)
    {s : ℕ → RealTest} (hs : ∀ n, Window (s n)) (hle : ∀ n y, s n y ≤ g y)
    (hm : Tendsto (fun n => ∫ y, s n y) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Point 2, (∫ y, powerKernel Δ x y * s n y) ≤ ε := by
  let B := sSup (Set.range fun y => |g y|)
  have hb (n : ℕ) (y : Point 2) : s n y ≤ B := by
    have hh := sup_bound g y
    rw [abs_of_nonneg (hg.2 y)] at hh
    exact (hle n y).trans hh
  have hp := (small_ball hd hd').const_mul B
  rw [mul_zero] at hp
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hpos,hnear⟩ := (hr.and
    ((hp.eventually_le_const (half_pos he)).filter_mono nhdsWithin_le_nhds)).exists
  have ht := hm.const_mul (r ^ (-2 * Δ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (half_pos he)] with n hn x
  exact (potential_split hd hd' (hs n) (hb n) hpos x).trans
    ((add_le_add hn hnear).trans_eq (add_halves ε))

theorem small (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    {g : RealTest} (hg : Window g) {s : ℕ → RealTest} (hs : ∀ n, Window (s n))
    (hle : ∀ n y, s n y ≤ g y) (hm : Tendsto (fun n => ∫ y, s n y) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : RealTest, Window f → (∫ y, f y) = 1 → Pencil.price μ f (s n) ≤ ε := by
  filter_upwards [potential_small hd hd' hg hs hle hm he] with n hn f hf hmass
  have hi := (hu f (s n)).1
  rw [Pencil.price_integral hu hf (hs n)]
  refine le_trans (b := ε * ∫ y, f y) ?_ (by rw [hmass,mul_one])
  rw [← integral_const_mul]
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_mono hi.integral_prod_left (f.integrable.const_mul ε) fun x => ?_
  simp only [mul_right_comm _ (f x), integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hn x) (hf.2 x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
