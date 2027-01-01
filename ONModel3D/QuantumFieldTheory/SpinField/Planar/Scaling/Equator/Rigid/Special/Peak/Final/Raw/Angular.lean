module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Fraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform angular bounds for both ends of a moving annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Source.Gate (Coefficient polynomial polynomial_zero safe safe_eq safe_pos coeff coeff_le
  factor factor_pos)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped ContDiff

namespace Angular

variable {P : Tile} {f g : Point 2 → ℝ} {n : ℕ}

def axis (x : Point 2) (A : ℝ) : Coefficient :=
  ((A/(2*Source.quadratic x)) • x,A^2/Source.quadratic x)

theorem positive (ha : 0 < A) (hx : A ≤ ‖x‖) : 0 < Source.quadratic x := by
  have hv := Source.Lattice.quadratic_lower x
  linarith only [hv,sq_pos_of_pos (ha.trans_le hx)]

theorem axis_le (ha : 0 < A) (hx : A ≤ ‖x‖) : ‖axis x A‖ ≤ 4 := by
  have hp := positive ha hx
  have hd := ha.trans_le hx
  have hv := Source.Lattice.quadratic_lower x
  rw [axis,Prod.norm_def,max_le_iff,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  constructor
  · field_simp
    linarith only [hv,mul_le_mul_of_nonneg_right hx hd.le,hp]
  field_simp
  linarith only [hv,pow_le_pow_left₀ ha.le hx 2]

theorem axis_factor (ha : 0 < A) (hx : A ≤ ‖x‖) (s : ℝ) (v : Point 2) :
    Q s (x+A • v) = Q s x * polynomial (axis x A) v := by
  have hp := positive ha hx
  simp only [Q,polynomial,axis,smul_dotProduct,smul_eq_mul,quadratic_add,dotProduct_smul,
    quadratic_smul]
  field_simp

theorem window_eq (hs : 0 < s) (d : ℝ) (x : Point 2) :
    Source.Cap.window d (atPoint s x) =
      Source.Cap.gate d (Q s x/D s x)*Source.Cap.gate d ((D s x)⁻¹) := by
  rw [Source.Cap.window,Source.Cap.opposite_origin,quadratic_atPoint hs.le]
  have he := Source.Cap.opposite_origin (atPoint s x)
  rw [quadratic_atPoint hs.le] at he
  have he' : Equator.Quiet.Sphere.chord 0 (atPoint s x)/4 = Q s x/D s x := by
    rw [show Equator.Quiet.Sphere.chord 0 (atPoint s x)/4 = 1-(1+Q s x)⁻¹ by
      linarith only [he]]
    have hd := D_pos hs.le x
    unfold Source.Motion.D at hd ⊢
    field_simp
    ring
  rw [he']
  rfl

theorem source_smooth (P : Tile) : ContDiff ℝ ∞ P.source :=
  by unfold Tile.source; fun_prop

theorem window_uniform :
    ∃ C ≥ (1:ℝ), ∀ {P B}, Patch P B → ∀ d : ℝ,
      ∀ x : Point 2, ‖x‖ ≤ 1 →
      Budget (fun v => Source.Cap.window d (atPoint P.s (P.source v))) x C := by
  obtain ⟨C,hC,h⟩ := fraction_uniform
  refine ⟨2^6*(C*C),one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hC hC),?_⟩
  intro P B e d x hx
  have hh := e.angle hx
  have ha := e.positive
  have h₁ : P.side ≤ ‖P.source x‖ := by linarith only [hh,ha]
  have hd := D_pos e.curve.le (P.source x)
  have hq : 0 < Q P.s (P.source x) := mul_pos e.curve (positive ha h₁)
  have hc : ‖coeff P.s (P.source x) P.side‖ ≤ 100 :=
    (coeff_le e.curve.le ha h₁).trans ((div_le_iff₀ (ha.trans_le h₁)).mpr
      (by linarith only [h₁,ha]))
  have hs : ContDiff ℝ ∞ (fun v => Q P.s (P.source v)) :=
    contDiff_const.mul ((Equator.Quiet.Sphere.smooth_radius.div_const _).comp (source_smooth P))
  have ht : ContDiff ℝ ∞ (fun v => D P.s (P.source v)) := contDiff_const.add hs
  have hf : ContDiff ℝ ∞ (fun v => Source.Cap.gate d (Q P.s (P.source v)/D P.s (P.source v))) :=
    (Source.Cap.gate_smooth d).comp (hs.div ht fun _ => (D_pos e.curve.le _).ne')
  have hg : ContDiff ℝ ∞ (fun v => Source.Cap.gate d ((D P.s (P.source v))⁻¹)) :=
    (Source.Cap.gate_smooth d).comp (ht.inv fun _ => (D_pos e.curve.le _).ne')
  have he (v) : P.source (x+v) = P.source x + P.side • v := by
    rw [Tile.source,Tile.source,smul_add,add_assoc]
  simp_rw [window_eq e.curve d]
  refine (h _ d (axis (P.source x) P.side) _ (div_pos hq hd)
    ((axis_le ha h₁).trans (by norm_num)) hc x _ hf ?_).mul
    (h _ d (0 : Coefficient) _ (inv_pos.mpr hd) (by norm_num) hc x _ hg ?_)
  · intro v
    simp only [he,Source.Gate.factor e.curve.le,axis_factor ha h₁]
    congr 1
    ring
  intro v
  simp only [he,Source.Gate.factor e.curve.le]
  rw [show polynomial 0 v = 1 by simp [polynomial],mul_one,mul_inv,div_eq_mul_inv]

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
