module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use the identical magnetic unit in the reference numerator
and denominator. The absolutely normalized scalar sits at the
third point, and the first two labels are both the first color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Mixed (Symbol Table)
open Cloud (time to_integer)
open Stress.Fixed.Construction.Response (mesh)
open Peak.Wall (terminal)
open Equator.Quiet.Profile (amp amp_pos level width bump)
open Frame (traceWord)
open Selection.Observation.Estimate.Single (spin)

variable {F : ℕ → Frame} {a : ℕ → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {u : Ultrafilter ℕ} {v : ℕ → ℝ} {s b h R : ℝ}

def scalar (F : Frame) (a : ℝ) : Observable := a⁻¹ • F.A
def reading (F : ℕ → Frame) (a : ℕ → ℝ) (j : ℕ) := scalar (F j) (a j)

def two : Fin 2 → Symbol := ![some 0, some 0]
def three : Fin 3 → Symbol := ![some 0, some 0, none]

def leg (s v : ℝ) : Point 2 := Pi.single 0 (exp (s-v))

def pair (F : Frame) (w : Site) :=
  (amp F.ν F.t)⁻¹ ^ 2 * ∫ σ, traceWord w σ ∂F.ν.toMeasure

def triple (F : Frame) (a : ℝ) (w z : Site) :=
  (amp F.ν F.t)⁻¹ ^ 2 * a⁻¹ * ∫ σ, (shift z F.A * traceWord w) σ ∂F.ν.toMeasure

theorem leg_norm (s b : ℝ) : ‖leg s b‖ = exp (s-b) := by
  simp [leg, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

theorem leg_ne (s b : ℝ) : leg s b ≠ 0 := by
  exact norm_pos_iff.mp ((exp_pos _).trans_eq (leg_norm s b).symm)

theorem pair_eq (F : Frame) (a : ℝ) (w : Site) :
    Transfer.productWord F.ν (Mixed.slot F.ν F.t (scalar F a) ∘ two) ![0, w] =
      pair F w := by
  rw [pair, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [two, Fin.prod_univ_two, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Mixed.slot, Mixed.magnetic, Pi.smul_apply, smul_eq_mul,
    traceWord, Pi.mul_apply, spin, shift, QFTInfra.LatticeMaximalCorrelation.translate,
    add_zero]
  ring

theorem triple_eq (F : Frame) (a : ℝ) (w z : Site) :
    Transfer.productWord F.ν (Mixed.slot F.ν F.t (scalar F a) ∘ three) ![0, w, z] =
      triple F a w z := by
  rw [triple, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [three, Fin.prod_univ_succ, Mixed.slot, Mixed.magnetic, scalar, traceWord,
    spin, shift, QFTInfra.LatticeMaximalCorrelation.translate]
  ring

theorem ratio_eq (F : Frame) (a : ℝ) (w z : Site) :
    F.traceTerm w z / a = triple F a w z / pair F w := by
  have hp := inv_pos.mpr (amp_pos F.ν F.t)
  rw [triple, mul_assoc, pair, mul_div_mul_left _ _ (pow_pos hp 2).ne',
    Frame.traceTerm, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem pair_lower (hν : IsFreeBoundaryState betaChi ν) (s : ℝ) :
    ∃ K > (0:ℝ), ∀ F : Frame, F.ν = ν → ∀ b, |b| ≤ 1 →
      K ≤ pair F (F.tracePoint s b) := by
  obtain ⟨D, _, hd⟩ := Equator.Quiet.Profile.smooth_bump hν
  obtain ⟨C, _, hc⟩ := Equator.Quiet.Profile.level_near hν
  refine ⟨exp (-(D+C+3/2*(|s|+1))), exp_pos _, ?_⟩
  intro F hF b hb
  have hu := (abs_le.mp (hc F.t (s-b))).1
  have ht := (abs_le.mp (hd F.t)).2
  have hv := abs_sub s b
  rw [← add_sub_assoc] at hu
  have he : -(D+C+3/2*(|s|+1)) ≤ level ν (F.t+s-b) - Equator.Quiet.Profile.smooth ν bump F.t := by
    linarith only [ht,hu,hv,hb]
  refine (exp_le_exp.mpr he).trans_eq ?_
  have ha : amp ν F.t ^ 2 = exp (Equator.Quiet.Profile.smooth ν bump F.t) := by
    rw [amp, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  change _ = pair F (site (width (F.t+s-b)))
  rw [pair, trace_integral (by rwa [hF]), hF, exp_sub, inv_pow, ha, level,
    exp_log (half_pos (Threshold.axial_pos hν _)), div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
