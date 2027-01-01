module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Distortion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two decays and the truncated moment denominator have a
common logarithmic lower bound throughout the physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

variable {U V X Z : ℝ}

def floor (d ε : ℝ) (n : ℕ) := exp (-((3+ε+n)*d))

theorem floor_center (h : Range B ρ L c x d) (he : 0 < ε) (n : ℕ) :
    floor d ε n ≤ (depth c)^(-3-ε) := by
  have hd := (abs_nonneg _).trans h.small
  rw [floor,rpow_def_of_pos (depth_pos c),exp_le_exp]
  linarith only [h.center,mul_le_mul_of_nonneg_left h.center he.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd]

theorem floor_sensor (h : Range B ρ L c x d) (he : 0 < ε) (hc : 1 ≤ C) (n : ℕ) :
    floor d ε n ≤ (depth c)^C * (depth x)^(-(5/2:ℝ)) := by
  refine le_trans ?_ (le_mul_of_one_le_left (rpow_nonneg (depth_pos x).le _)
    (one_le_rpow (depth_one c) (zero_le_one.trans hc)))
  have hd := (abs_nonneg _).trans h.small
  rw [floor,rpow_def_of_pos (depth_pos x),exp_le_exp]
  linarith only [h.support,hd,mul_nonneg he.le hd,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd]

theorem floor_truncated (h : Range B ρ L c x d) (he : 0 < ε) (hc : 1 ≤ C) (n : ℕ) :
    floor d ε n ≤ (depth c*depth x)^C / (min (depth x) L)^n := by
  have hd := (abs_nonneg _).trans h.small
  have hl := zero_lt_one.trans_le h.size
  have hh := lt_min (depth_pos x) hl
  rw [le_div_iff₀ (pow_pos hh _)]
  refine le_trans ?_ (one_le_rpow (one_le_mul_of_one_le_of_one_le
    (depth_one c) (depth_one x)) (zero_le_one.trans hc))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le
    ((min_le_right ..).trans ((log_le_iff_le_exp hl).mp h.wide)) n) (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_one_iff]
  linarith only [hd,mul_nonneg he.le hd]

theorem lower (h : Range B ρ L c x d) (_he : 0 < ε) (hp : 0 < P)
    (hk : 4*P ≤ κ) (hc : 1 ≤ C) (hX : floor d ε n ≤ X) (a : ℝ) :
    exp (-(exponent n ε*d))*a^2 ≤ scale a B ρ L κ C * X := by
  have hd := (abs_nonneg _).trans h.small
  have hs := scale_lower h hp hk hc a
  have hx : 0 < floor d ε n := exp_pos _
  refine le_trans ?_ (mul_le_mul hs hX hx.le
    ((mul_nonneg (sq_nonneg _) (exp_pos _).le).trans hs))
  rw [mul_assoc,floor,← exp_add,mul_comm _ (a^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exponent,exp_le_exp]
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
