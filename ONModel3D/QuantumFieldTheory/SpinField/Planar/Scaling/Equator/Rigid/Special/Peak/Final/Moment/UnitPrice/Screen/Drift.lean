module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screen.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The resource budget absorbs drift near either endpoint. Keep
the factor two from the geometric enlargement within the fixed
exponential slack in the coefficient bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (driveTest)
open Moment.Trial (Tails Envelope schedule)
open Moment.Guard (Scope)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c y : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n j P k : ℕ}
variable {S₀ : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {O : Set (FieldLaw 2)} {Z W η : ℝ} {N : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

include h u

theorem large : K ≤ high K C ρ L c x :=
  (h.outer_size u).1.trans ((h.region u).2.2.1.trans (h.covers u).1)

theorem unit : 1 ≤ high K C ρ L c x := h.one.trans (large h u)

theorem high_le : K*radius ρ L c x ≤ high K C ρ L c x := by
  have ht := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (h.basic u).1 (depth_one x)) u.size) (depth_one c)
  exact mul_le_mul_of_nonneg_left
    ((rpow_one _).ge.trans (rpow_le_rpow_of_exponent_le ht h.cost)) (zero_le_one.trans h.one)

include s

theorem drift (hy : ‖y‖ ≤ depth x) :
    |Source.Insertion.drift F.ν (F.t+ω y)/a| ≤ high K C ρ L c x := by
  have ht := Chart.plate h.packet s u h.widths h.epoch h.range (visible h u hy)
  have ha := h.positive
  have hp := h.packet.exponent
  have hD := zero_lt_one.trans_le h.packet.budget
  have hv := (s.length_bound u y).2
  rw [Chart.lengths] at hv
  have he : exp (2*p*|ω y|) ≤ exp 1*ρ⁻¹*depth (y-c) := by
    rw [← exp_log (depth_pos (y-c))]
    conv_rhs => lhs; rhs; rw [← exp_log (inv_pos.mpr u.unit.1),log_inv]
    rw [← exp_add,← exp_add,exp_le_exp]
    have hi : 4*p ≤ 1 := by linarith only [h.small]
    have hn := log_nonpos u.unit.1.le u.unit.2
    have hh := log_nonneg (depth_one (y-c))
    linarith only [hi,mul_le_mul_of_nonpos_right hi hn,hn,
      mul_le_mul_of_nonneg_right hi hh,mul_le_mul_of_nonneg_left hv hp.le]
  have hh : depth (y-c) ≤ 2*(depth x*L*depth c) := by
    have hx := depth_one x
    have hc := depth_one c
    have h₁ := le_mul_of_one_le_right (zero_le_one.trans hx) u.size
    have h₂ := le_mul_of_one_le_right ((zero_le_one.trans hx).trans h₁) hc
    have h₃ := le_mul_of_one_le_left (zero_le_one.trans hc) (hx.trans h₁)
    unfold depth at h₁ h₂ h₃ hy ⊢
    linarith only [h₁,h₂,h₃,hy,norm_sub_le y c]
  have hr := (inv_pos.mpr u.unit.1).le
  have h₁ : D*(exp 1*2) ≤ K := by
    refine le_trans ?_ h.shift
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1)
      (mul_pos hD (exp_pos 1)).le]
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  refine (h.drift _ ht).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity)).trans ?_)
  have hu : 0 ≤ radius ρ L c x := zero_le_one.trans (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (h.basic u).1 (depth_one x)) u.size) (depth_one c))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h₁ hu).trans (high_le h u)) ha.le)
  unfold radius
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen
end
