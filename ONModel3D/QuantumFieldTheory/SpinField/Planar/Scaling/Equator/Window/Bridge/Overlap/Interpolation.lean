module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two endpoints need separate costs when the observation tables overlap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

private theorem interpolate {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Bounded f)
    {P L H X Y : ℝ} (hp : 0 < P) (hx : 0 < X) (hy : 0 < Y)
    (h₁ : (∫ z, |f z| ∂μ) ≤ L * P * X^7)
    (h₈ : (∫ z, |f z|^8 ∂μ) ≤ H * P^8 * Y^7) :
    (∫ z, |f z|^2 ∂μ) ≤ (L+H) * P^2 * (X^6 * Y) := by
  let d := P * Y / X
  have hd : 0 < d := by unfold d; positivity
  have hu := (hf.abs.const_mul d).integrable μ
  have hv := ((hf.abs.pow 8).integrable μ).div_const (d^6)
  have he := integral_mono ((hf.abs.pow 2).integrable μ) (hu.add hv)
    (fun z => Bridge.truncate hd (abs_nonneg (f z)))
  simp only [Pi.add_apply,integral_add hu hv,integral_const_mul,integral_div] at he
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hd.le)
    (div_le_div_of_nonneg_right h₈ (pow_nonneg hd.le 6))).trans_eq ?_)
  unfold d
  field_simp

theorem second {I E K : Type} [Fintype I] [Fintype E] [Fintype K] [DecidableEq I]
    (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (D : Finset I)
    (i j : Fin 2) (a b : I) {P L H ν : ℝ} {r : ℕ} {S : Finset Site} {x y : Site}
    (hp : 0 < P)
    (h₁ : A.moment g D i j a b 1 ≤ L * P * proximity r x y ^ (2*ν))
    (h₈ : A.moment g D i j a b 8 ≤ H * P^8 * product r S x y ^ (8*ν)) :
    A.moment g D i j a b 2 ≤ (L+H) * P^2 * kernel ν r S x y := by
  have hf : Bounded (fun z : (I → Spin 2) × (K → ℝ) => A.cov g D z.1 z.2 i j a b) :=
    ⟨(A.cov_cont g D i j a b).measurable, 2, fun _ => A.cov_bound g D _ _ i j a b⟩
  have hx := proximity_pos r x y
  have hy := zero_lt_one.trans_le (product_one r S x y)
  rw [A.moment_joint] at h₁ h₈ ⊢
  simp only [pow_one] at h₁
  refine le_trans (interpolate _ hf hp
    (Real.rpow_pos_of_pos hx (2*ν/7)) (Real.rpow_pos_of_pos hy (8*ν/7))
    (L := L) (H := H) ?_ ?_) ?_
  · rw [← Real.rpow_mul_natCast hx.le]
    exact h₁.trans_eq (by push_cast; ring_nf)
  · rw [← Real.rpow_mul_natCast hy.le]
    exact h₈.trans_eq (by push_cast; ring_nf)
  rw [kernel,← Real.rpow_mul_natCast hx.le]
  exact le_of_eq (by push_cast; ring_nf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
