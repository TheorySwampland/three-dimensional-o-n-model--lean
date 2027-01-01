module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Extra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the common spatial power from constants depending on the screening order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {Z T P N Y₁ Y₂ Z₁ Z₂ ε η C₀ C₁ K₀ K₁ δ γ : ℝ} {j b₀ : ℕ}

structure Limit (C₀ C E K N T Z ε η : ℝ) (b₀ j : ℕ) : Prop where
  unit : 1 ≤ C₀
  power : 1 ≤ C
  bound : 1 ≤ K
  norm : 1 ≤ N
  cost : 1 ≤ Z
  exp : C*b₀ ≤ E
  mix : C₀+C ≤ E
  root : N*K ≤ T
  screen : N*20^j ≤ T
  extra : Z*K^b₀ ≤ T
  small : 0 < ε
  narrow : ε ≤ 1
  decay : ε ≤ η/2

namespace Limit

variable (h : Limit C₀ C E K N T Z ε η b₀ j)
include h

theorem previous : C₀ ≤ E := by linarith only [h.power,h.mix]
theorem full : 1 ≤ E := h.unit.trans h.previous
theorem paid : N ≤ T := (le_mul_of_one_le_right (zero_le_one.trans h.norm) h.bound).trans h.root
theorem pos : 1 ≤ T := h.norm.trans h.paid

theorem enlarged (hr : 1 ≤ R) (a : ℝ) :
    Z*a^2*(K*R^C)^b₀ ≤ T*a^2*R^E := by
  have hk := h.bound
  have hz := h.cost
  rw [mul_pow,← rpow_mul_natCast (zero_le_one.trans hr)]
  refine le_trans (b := Z*K^b₀*a^2*R^(C*b₀)) (le_of_eq (by ring)) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right h.extra (sq_nonneg _))
    (rpow_le_rpow_of_exponent_le hr h.exp) (by positivity)
    (mul_nonneg (zero_le_one.trans h.pos) (sq_nonneg _))

end Limit

theorem radius_size (u : Range 1 ρ L c x m) : L ≤ radius ρ L c x := by
  have hi := one_le_mul_of_one_le_of_one_le ((one_le_inv₀ u.unit.1).mpr u.unit.2) (depth_one x)
  have hv := le_mul_of_one_le_left (zero_le_one.trans u.size) hi
  exact hv.trans (le_mul_of_one_le_right ((zero_le_one.trans u.size).trans hv) (depth_one c))

theorem Two.short (h : Two ε C₀ (a^2*N) ρ L c x V)
    (u : Range 1 ρ L c x m) (hn : 1 ≤ N) (he : 0 < ε) :
    |V| ≤ N*a^2*L^C₀ := by
  have hl := u.size
  have hr := u.unit
  have hh := hr.1
  have hm : ρ^(11/5:ℝ) ≤ 1 :=
    (rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by norm_num : (0:ℝ) ≤ 11/5)).trans_eq
      (rpow_zero _)
  have hd : depth c^(-3-ε) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le (depth_one _) (by linarith only [he] : -3-ε ≤ 0)).trans_eq
      (rpow_zero _)
  have hx := h.1.trans (mul_le_of_le_one_right (by positivity) hd)
  exact hx.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity : 0 ≤ a^2*N) hm).trans_eq (mul_comm _ _))
    (by positivity))

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
