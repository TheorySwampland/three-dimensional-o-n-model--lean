module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Comparison.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A ratio of lowest projections cancels the magnetic component.
Control this ratio by the ordinary difference before estimating the
translated stencil. Both estimates are uniform over the choice of law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory StatisticalMechanics Filter
open Stress (ConformalLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match.Sphere
open Meet.Restart (shift preserving)

variable {μ : FieldLaw 2} {m : ℕ} {w : Site → ℝ} {Δ ζ C W h : ℝ}

variable {X Y : Row} {lo hi M ξ : ℝ}

theorem ratio {x y : ℝ} (hl : 0 < lo) (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi)
    (hd : (x-y)^2 ≤ M * Row.pair μ (remainder X Y 1) (remainder X Y 1)) :
    x/y ∈ Set.Icc (lo/hi) (hi/lo) ∧
    (x/y-1)^2 ≤ M/lo^2 * Row.pair μ (remainder X Y 1) (remainder X Y 1) := by
  have hy' := hl.trans_le hy.1
  have ht := hy'.trans_le hy.2
  refine ⟨⟨div_le_div₀ (hl.trans_le hx.1).le hx.1 hy' hy.2,div_le_div₀ ht.le hx.2 hl hy.1⟩,?_⟩
  rw [div_sub_one hy'.ne',div_pow,div_mul_eq_mul_div]
  exact div_le_div₀ ((sq_nonneg _).trans hd) hd (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le hy.1 _)

theorem comparison (hz : 0 < ζ) (he : Δ+ζ ≤ 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hl : 0 < lo) (hi W : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ {μ : FieldLaw 2} {h : ℝ}, ConformalLaw μ h →
      ∀ {X Y : Row} {x y : ℝ}, X.square μ → Y.bounded → x ∈ Set.Icc lo hi → y ∈ Set.Icc lo hi →
      (x-y)^2 ≤ M * Row.pair μ (remainder X Y 1) (remainder X Y 1) →
      Pair μ Δ ζ C (remainder X Y (x/y)) →
      x/y ∈ Set.Icc (lo/hi) (hi/lo) ∧
      (x/y-1)^2 ≤ M/lo^2 * Row.pair μ (remainder X Y 1) (remainder X Y 1) ∧
      ∀ w : Site → ℝ, (∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) →
      (∫ ω, (∑ i ∈ box m, w i * (((width m:ℝ)^Δ) *
        ((remainder X Y (x/y)).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤
        ξ * Row.pair μ (remainder X Y 1) (remainder X Y 1) := by
  have hd : 0 < 2*(1+M/lo^2) := by positivity
  filter_upwards [small hz C W (div_pos hξ hd)] with m hm
  intro μ h hc X Y x y hs ht hx hy hxy hp
  obtain ⟨hr,hr'⟩ := ratio hl hx hy hxy
  refine ⟨hr,hr',fun w hw => ?_⟩
  have hu : (remainder X Y (x/y)).square μ := hs.join (ht.square μ) _ _
  refine (row hc he hC hu hp hw).trans ?_
  rw [← mul_assoc,mul_div_right_comm]
  exact (mul_le_mul hm (Decay.norm_bound hs ht hr') (Row.pair_nonneg ..)
    (div_pos hξ hd).le).trans_eq (by rw [← mul_assoc,div_mul_cancel₀ _ hd.ne'])

theorem single (hz : 0 < ζ) (he : Δ+ζ ≤ 1) (hC : 0 ≤ C)
    (hi W : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ {μ : FieldLaw 2} {h : ℝ}, ConformalLaw μ h →
      ∀ {X U : Row} {x : ℝ}, X.bounded → U.square μ → Row.pair μ U U ≤ 2 →
      |x| ≤ hi → Pair μ Δ ζ C (remainder X U x) →
      ∀ w : Site → ℝ, (∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) →
      (∫ ω, (∑ i ∈ box m, w i * (((width m:ℝ)^Δ) *
        ((remainder X U x).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure) ≤ ξ := by
  have hd : 0 < 2*(1+hi^2*2) := by positivity
  filter_upwards [small hz C W (div_pos hξ hd)] with m hm
  intro μ h hc X U x hx hu hU hhi hp w hw
  have hs := hx.square μ
  have hx' : Row.pair μ X X ≤ 1 := by
    rw [Row.pair_self]
    refine (integral_mono hs (integrable_const 1) (fun ω => ?_)).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hx ω)
  have hr : (remainder X U x).square μ := hs.join hu _ _
  have hb : Row.pair μ (remainder X U x) (remainder X U x) ≤ 2*(1+hi^2*2) := by
    refine (remainder_bound hs hu x).trans (mul_le_mul_of_nonneg_left
      (add_le_add hx' ?_) (by norm_num))
    rw [← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hhi _) hU (Row.pair_nonneg ..) (sq_nonneg _)
  refine (row hc he hC hr hp hw).trans ?_
  rw [← mul_assoc,mul_div_right_comm]
  exact (mul_le_mul hm hb (Row.pair_nonneg ..) (div_pos hξ hd).le).trans_eq
    (div_mul_cancel₀ _ hd.ne')

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
