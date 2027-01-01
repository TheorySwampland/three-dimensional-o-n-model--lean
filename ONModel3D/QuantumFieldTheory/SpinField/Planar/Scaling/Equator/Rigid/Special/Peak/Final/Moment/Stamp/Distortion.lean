module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Aperture errors decay faster than every retained angular weight.
Changing the magnetic unit consumes only the chosen arbitrarily
small power of that unit. -/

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

theorem stretch (hb : 0 < B) (_hp : 0 < P) (hk : 4*P ≤ κ) :
    (Unit.stretch B (2*P))^2 ≤ B^κ+B^(-κ) := by
  rw [Unit.stretch,sq,← exp_add,rpow_def_of_pos hb,rpow_def_of_pos hb]
  rcases le_total 0 (log B) with h|h
  · rw [abs_of_nonneg h]
    exact (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hk h] :
        2*P*log B+2*P*log B ≤ log B*κ)).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_nonpos h]
  exact (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonpos_left hk h] :
      2*P*(-log B)+2*P*(-log B) ≤ log B*(-κ))).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem scale_upper (h : Range B ρ L c x d) (hp : 0 < P) (hk : 4*P ≤ κ)
    (hc : 1 ≤ C) (a : ℝ) :
    scale (Unit.total a B P) 1 ρ L 1 C ≤ B^2*(2 * scale a B ρ L κ C) := by
  have hb := h.positive
  have hr := h.unit.1
  have hl := zero_lt_one.trans_le h.size
  have hh := zero_lt_one.trans_le hc
  rw [scale,scale,Unit.total,mul_pow]
  have he := mul_le_mul_of_nonneg_left (stretch h.positive hp hk)
    (show 0 ≤ 2*a^2*ρ^(11/5:ℝ)*(C*L^C) by positivity)
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · rw [one_pow,inv_one,one_rpow,one_rpow]
    ring
  field_simp

theorem scale_lower (h : Range B ρ L c x d) (hp : 0 < P) (hk : 4*P ≤ κ)
    (hc : 1 ≤ C) (a : ℝ) : a^2*exp (-(5*d)) ≤ scale a B ρ L κ C := by
  have hd := (abs_nonneg _).trans h.small
  have ht := (le_abs_self _).trans h.small
  have hb := h.positive
  have hr := h.unit.1
  have hl := zero_lt_one.trans_le h.size
  have hC := zero_lt_one.trans_le hc
  have h₁ : exp (-(2*d)) ≤ (B^2)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (sq_pos_of_pos hb)
      ((log_le_iff_le_exp (sq_pos_of_pos hb)).mp (by
        rw [log_pow,Nat.cast_ofNat]
        linarith only [ht]))
  have h₂ : exp (-(3*d)) ≤ ρ^(11/5:ℝ) := by
    rw [rpow_def_of_pos hr,exp_le_exp]
    linarith only [hd,h.narrow]
  have h₃ := (one_le_pow₀ (Unit.stretch_ge B (mul_pos two_pos hp).le) (n := 2)).trans
    (stretch hb hp hk)
  have h₄ := one_le_mul_of_one_le_of_one_le hc (one_le_rpow h.size hC.le)
  have he := mul_le_mul h₁ h₂ (exp_pos _).le (by positivity)
  rw [← exp_add,show -(2*d)+ -(3*d) = -(5*d) by ring] at he
  rw [scale,mul_assoc (a^2) _ (ρ^(11/5:ℝ))]
  exact ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) h₃)).trans (le_mul_of_one_le_right
      (by positivity) h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
