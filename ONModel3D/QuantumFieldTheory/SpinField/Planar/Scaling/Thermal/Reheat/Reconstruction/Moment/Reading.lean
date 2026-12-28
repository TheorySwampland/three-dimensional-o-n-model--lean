module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Countable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.Tactic.FieldSimp

/-! Read the dyadic dipole sequence using one unscaled lattice field
and the measured axial pair. The normalizing multiplier of an
arbitrary realization cancels exactly, before taking a limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Critical.Drop (axial)
open StatisticalMechanics.PhaseDiagram
open Infrared (Dipole dipoleCov covariance tendsto_covariance)
open Length (Band)
open scoped Topology

def score (Y : FieldLaw 2) (H A : Dipole) (Δ e : ℝ) (k : ℕ) :=
  ((2:ℝ)^k)^e * covariance Y (fun t => t^(-2*Δ)) H A 1 (2^k)

def plain : Spacing → Spacing := fun _ => ⟨1,zero_lt_one⟩

def observe (S : LatticeFamily) (H A : Dipole) (Δ e β : ℝ) (u : Spacing) (k : ℕ) :=
  score (law (XY.freeState β) S plain u) H A Δ e k /
    (axial (XY.freeState β) (meshRadius u))^2

private theorem dipole_smul (Y : FieldLaw 2) (r : ℝ) (H A : Dipole) :
    dipoleCov (Y.map (fun ω => r • ω)) H A = r^4 * dipoleCov Y H A := by
  simp only [dipoleCov, moment_map_smul,List.length_cons,List.length_nil,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem score_smul (Y : FieldLaw 2) (r : ℝ) (H A : Dipole) (Δ e : ℝ) (k : ℕ) :
    score (Y.map (fun ω => r • ω)) H A Δ e k = r^4 * score Y H A Δ e k := by
  simp only [score,covariance,dipole_smul,← Finset.mul_sum]
  ring

variable {S : LatticeFamily} {b : ℕ → Band} {a z : ℕ → Spacing} {Y : FieldLaw 2}

theorem observe_limit (h : Realization S b a z Y) (hS : IsRawField S)
    (H A : Dipole) (Δ e : ℝ) (k : ℕ) :
    Tendsto (fun j => observe S H A Δ e (b j) (a j) k) atTop (𝓝 (score Y H A Δ e k)) := by
  have ht := (tendsto_covariance h.field (fun t => t^(-2*Δ)) H A 1 (2^k)).const_mul (((2:ℝ)^k)^e)
  have hu := ht.div (h.unit.pow 2) (by norm_num)
  rw [one_pow,div_one] at hu
  refine hu.congr fun j => ?_
  change score (law (XY.freeState (b j)) S (fun _ => z j) (a j)) H A Δ e k /
    ((z j).val ^ 2 * axial (XY.freeState (b j)) (meshRadius (a j))) ^ 2 = _
  rw [law_change _ hS plain, score_smul,mul_pow,← pow_mul]
  simp only [plain,div_one]
  exact mul_div_mul_left _ _ (pow_ne_zero 4 (z j).property.ne')

theorem fit_score (Y : FieldLaw 2) (H A : Dipole) (Δ e α p : ℝ) :
    fit (score Y H A Δ e) α p = residual Y H A Δ e α p 1 := by
  funext k
  have hw : weight (e + 4*α) k = weight e k * weight (4*α) k := by
    rw [weight,weight,weight,neg_add,Real.rpow_add (by positivity)]
  have hi : ((2:ℝ)^k)^e = (weight e k)⁻¹ := by
    rw [weight,Real.rpow_neg (by positivity),inv_inv]
  rw [fit,score,residual,mul_one,hw,hi]
  have hp := weight_pos e k
  have hq := weight_pos (4*α) k
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
