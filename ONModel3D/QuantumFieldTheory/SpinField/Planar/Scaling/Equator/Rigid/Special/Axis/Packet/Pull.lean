module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Bound
import Mathlib.Tactic.Linarith

/-! The real profile on the positive half-line obtained by moving the past tip to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Poisson (squeeze)

variable {a b t R : ℝ}

def start (q a b : ℝ) (g : ℝ → ℝ) (y : ℝ) :=
  squeeze q (-1/b) g (y - Tip.join a b)

theorem point (hR : 0 < R) (ha : 4*R < a) (hb : 4*R < b)
    {x : ℝ} (hx : x ∈ Icc (-R) R) : x ∈ Ioo (-a) b :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem small (hR : 0 < R) (hb : 4*R < b) : |-1/b| ≤ (4*R)⁻¹ := by
  rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith only [hR,hb] : 0 < b),one_div]
  exact (inv_strictAnti₀ (by positivity) hb).le

theorem start_support (q a b : ℝ) (g : ℝ → ℝ) :
    tsupport (start q a b g) ⊆
      (fun y => y - Tip.join a b) ⁻¹' tsupport (squeeze q (-1/b) g) := by
  refine closure_minimal (fun y hy => subset_tsupport _ ?_)
    ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
  exact hy

theorem start_compact (q a : ℝ) (hR : 0 < R) (hb : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) : HasCompactSupport (start q a b g) := by
  have hk := Poisson.squeeze_compact q hR hs (small hR hb)
  refine (hk.isCompact.image (continuous_id.add (continuous_const (y := Tip.join a b)))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  intro y hy
  exact ⟨_,start_support q a b g hy,sub_add_cancel _ _⟩

theorem start_smooth (q a : ℝ) (hR : 0 < R) (hb : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (start q a b g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hd : ContDiff ℝ ∞ (fun x : ℝ => (-1/b,x-Tip.join a b)) := by fun_prop
  exact (Poisson.squeeze_smooth q hR hs hg (small hR hb) (y-Tip.join a b)).comp y
    (f := fun x : ℝ => (-1/b,x-Tip.join a b)) hd.contDiffAt

theorem start_translate (q a b : ℝ) (g : ℝ → ℝ) (F : ℝ → ℂ) :
    (∫ y : ℝ, (start q a b g y:ℂ) * F y) =
      ∫ y : ℝ, (squeeze q (-1/b) g y:ℂ) * F (Tip.join a b+y) := by
  rw [← integral_add_left_eq_self (fun y => (start q a b g y:ℂ) * F y) (Tip.join a b)]
  simp only [start,add_sub_cancel_left]

theorem start_phase (q a b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    value (start q a b g) x =
      Complex.exp (I * x * Tip.join a b) * Poisson.transform (squeeze q (-1/b) g) x := by
  rw [value,start_translate q a b g (fun y => Complex.exp (I*x*y)),Poisson.transform,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [ofReal_add,mul_add,Complex.exp_add,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
