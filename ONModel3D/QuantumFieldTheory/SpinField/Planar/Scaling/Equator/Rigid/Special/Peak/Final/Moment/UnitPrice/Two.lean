module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Record simultaneous estimates in the two distance variables. -/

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

variable {γ Z T N Q P : ℝ}


def Two (β C K ρ L : ℝ) (c x : Point 2) (v : ℝ) :=
  |v| ≤ K * ρ^(11/5:ℝ) * L^C * depth c^(-3-β) ∧
  |v| ≤ K * ρ^(11/5:ℝ) * (L*depth c)^C * depth x^(-(5/2:ℝ))

theorem Two.mono (h : Two β C K ρ L c x V)
    (hr : 0 < ρ) (hl : 1 ≤ L) (hk : 0 ≤ K) (hb : γ ≤ β)
    (ha : C ≤ A) (hm : K ≤ N) : Two γ A N ρ L c x V := by
  have hn := hk.trans hm
  have hd := depth_one c
  have hx := depth_pos x
  have he := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ρ^(11/5:ℝ))
  exact ⟨h.1.trans (mul_le_mul
    (mul_le_mul he (rpow_le_rpow_of_exponent_le hl ha) (by positivity) (by positivity))
    (rpow_le_rpow_of_exponent_le hd (by linarith only [hb])) (by positivity) (by positivity)),
    h.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul he (rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hl hd) ha)
        (by positivity) (by positivity)) (by positivity))⟩

theorem Two.sub (h : Two β C K ρ L c x V) (f : Two β C N ρ L c x T) :
    Two β C (K+N) ρ L c x (V-T) :=
  ⟨(abs_sub V T).trans ((add_le_add h.1 f.1).trans_eq (by ring)),
    (abs_sub V T).trans ((add_le_add h.2 f.2).trans_eq (by ring))⟩

theorem Two.inflate (h : Two β C K ρ L c x V) (a : ℝ) :
    Two β C (a^2*K) ρ L c x (a^2*V) := by
  unfold Two
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact ⟨(mul_le_mul_of_nonneg_left h.1 (sq_nonneg a)).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left h.2 (sq_nonneg a)).trans_eq (by ring)⟩

def inward (P T Z K : ℝ) := 4*P*T*Z*K^162
def outward (P T Z K : ℝ) := 3*8^3*2^(17/4:ℝ)*P*T*Z*K^78
def common (P T Z K : ℝ) := max (inward P T Z K * (4*K)^3) (outward P T Z K)
def central (C β : ℝ) := 160*C+β/2
def remote (C : ℝ) := 77*C+7

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
