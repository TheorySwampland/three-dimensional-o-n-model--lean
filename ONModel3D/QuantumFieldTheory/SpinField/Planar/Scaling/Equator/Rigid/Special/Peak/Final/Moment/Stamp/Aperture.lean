module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only units above one can force a change of aperture. In that case
the square of the new width is below the old width and all resulting
costs satisfy the prescribed exponential error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}


open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

def changed (w : Window) (r : Rates) (M B : ℝ) :=
  widen w (max w.v (middle r M B))

theorem changed_unit (hb : 0 < B) (r : Rates) (M : ℝ) :
    Unit.window B (changed (band r M) r M B) = shifted r M B := by
  have h : max (band r M).v (middle r M B)/B =
      max ((band r M).v/B) (small r M B) := by
    rw [← max_div_div_right hb.le,middle_div hb]
  simp only [changed,widen,Unit.window,shifted,adjusted,h]

theorem changed_eq (hb : B ∈ Ioc (0:ℝ) 1) (r : Rates) (M : ℝ) :
    changed (band r M) r M B = band r M := by
  have h : middle r M B ≤ (band r M).v :=
    exp_le_exp.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (log_nonpos hb.1.le hb.2) zero_le_two))
  rw [changed,max_eq_left h]
  rfl

namespace Fine

variable (h : Fine r G μ e σ Λ)
include h

theorem aperture_size (hm : 0 ≤ M) (hb : 1 ≤ B) (hB : |log B| ≤ margin r M) :
    middle r M B ∈ Icc (band r M).v (band r M).u ∧
      middle r M B ^ 2 ≤ (band r M).v ∧
      middle r M B ≤ exp (-(r.b*M)/2) := by
  have hh := (le_abs_self _).trans hB
  unfold margin at hh
  have hi := mul_le_mul_of_nonneg_right h.narrow hm
  have hf := mul_le_mul_of_nonneg_right h.fine hm
  have hs := mul_nonneg h.field.le hm
  change exp (-r.b*M+log B/2) ∈ Icc (exp (-r.b*M)) (exp (-r.b₂*M)) ∧
    exp (-r.b*M+log B/2)^2 ≤ exp (-r.b*M) ∧ exp (-r.b*M+log B/2) ≤ _
  rw [sq,← exp_add]
  exact ⟨⟨exp_le_exp.mpr (by linarith only [log_nonneg hb]),
    exp_le_exp.mpr (by linarith only [hi,hh,hf,hs])⟩,
    exp_le_exp.mpr (by linarith only [hi,hh,hf,hs]),
    exp_le_exp.mpr (by linarith only [hi,hh,hf,hs])⟩

theorem cost_le (hm : 0 ≤ M) (hT : 4*T ≤ reach r M)
    (hp : 0 ≤ v) (hv : v ≤ exp (-(r.b*M)/2)) :
    4*T*reach r M^113*v^(σ/4) ≤ exp (-(Λ * margin r M)) := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hT (pow_nonneg (exp_pos _).le _))
    (rpow_nonneg hp _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hp hv (div_nonneg h.rate.le (by norm_num))) (by unfold reach; positivity)).trans ?_
  unfold reach margin
  rw [← exp_mul_natCast,← exp_add,← exp_mul,← exp_add,exp_le_exp]
  push_cast
  have he := mul_le_mul_of_nonneg_right h.room hm
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.width hm)
    (zero_le_one.trans h.unit)
  have ht := mul_nonneg (zero_le_one.trans h.unit) (mul_nonneg h.high.le hm)
  linarith only [he,hh,ht,mul_nonneg h.high.le hm]

end Fine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
