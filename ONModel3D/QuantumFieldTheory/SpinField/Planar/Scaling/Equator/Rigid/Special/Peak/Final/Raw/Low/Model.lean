module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single smooth continuation of the local length function in
the rescaled curvature coordinate. Nonnegative curvature retains
the physical length exactly on the whole space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open scoped ContDiff
open Source.Gate (safe safe_pos safe_eq)
namespace Model

variable {v z : Point 2} {A : ℝ}

abbrev Parameters := (ℝ × ℝ) × ℝ × Point 2 × Point 2

abbrev Directions := Point 2 × ℝ

def gain (p : Parameters) :=
  safe (D p.2.1 p.2.2.1) / safe (D (p.1.2^2*p.2.1) p.2.2.1)

def argument (p : Parameters) :=
  (exp p.1.1 * gain p)⁻¹ • p.2.2.2 + p.1.2 • p.2.2.1

def value (p : Parameters) :=
  p.1.1 + log (gain p) + log (safe (D p.2.1 (argument p)))

theorem smoothD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {v : E → Point 2} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun y => D (a y) (v y)) :=
  contDiff_const.add (ha.mul ((Equator.Quiet.Sphere.smooth_radius.div_const _).comp hv))

theorem gain_pos (p : Parameters) : 0 < gain p := div_pos (safe_pos _) (safe_pos _)

theorem gain_regular : ContDiff ℝ ∞ gain := by
  have h₁ : ContDiff ℝ ∞ (fun p : Parameters => D p.2.1 p.2.2.1) :=
    smoothD (by fun_prop) (by fun_prop)
  have h₂ : ContDiff ℝ ∞ (fun p : Parameters => D (p.1.2^2*p.2.1) p.2.2.1) :=
    smoothD (by fun_prop) (by fun_prop)
  exact (Angular.safe_regular.comp h₁).div (Angular.safe_regular.comp h₂)
    (fun _ => (safe_pos _).ne')

theorem argument_regular : ContDiff ℝ ∞ argument := by
  have ht : ContDiff ℝ ∞ (fun p : Parameters => (exp p.1.1 * gain p)⁻¹) :=
    (((contDiff_fst.comp contDiff_fst).exp).mul gain_regular).inv
      (fun _ => (mul_pos (exp_pos _) (gain_pos _)).ne')
  have hu : ContDiff ℝ ∞ (fun p : Parameters => p.1.2 • p.2.2.1) := by fun_prop
  have hy : ContDiff ℝ ∞ (fun p : Parameters => p.2.2.2) := by fun_prop
  exact (ht.smul hy).add hu

theorem regular : ContDiff ℝ ∞ value := by
  have hd : ContDiff ℝ ∞ (fun p : Parameters => D p.2.1 (argument p)) :=
    smoothD (by fun_prop) argument_regular
  exact ((contDiff_fst.comp contDiff_fst).add
    (gain_regular.log fun _ => (gain_pos _).ne')).add
      ((Angular.safe_regular.comp hd).log fun _ => (safe_pos _).ne')

theorem exact_gain {p : Parameters} (hp : 0 ≤ p.2.1) :
    gain p = U p.2.1 p.2.2.1 p.1.2 := by
  have h (a : ℝ) (ha : 0 ≤ a) : 1/16 ≤ D a p.2.2.1 :=
    (by norm_num : (1:ℝ)/16 ≤ 1).trans (le_add_of_nonneg_right (Q_nonneg ha _))
  rw [gain,safe_eq (h _ hp),safe_eq (h _ (mul_nonneg (sq_nonneg _) hp)),Source.Gate.U_eq]

theorem exact_value (p : Parameters) (hp : 0 ≤ p.2.1) :
    value p = lengthLog p.1.1 p.2.1 p.2.2.1 p.1.2 p.2.2.2 := by
  have he : 1/16 ≤ D p.2.1 (argument p) :=
    (by norm_num : (1:ℝ)/16 ≤ 1).trans (le_add_of_nonneg_right (Q_nonneg hp _))
  rw [value,safe_eq he,argument,exact_gain hp]
  rfl

theorem rescale (hℓ : 0 < ℓ) (t s u : ℝ) (x y : Point 2) :
    lengthLog t (s*ℓ^2) (ℓ⁻¹ • x) u (ℓ⁻¹ • y) = lengthLog t s x u y := by
  have he (v : Point 2) : Q (s*ℓ^2) (ℓ⁻¹ • v) = Q s v := by
    rw [Q,Q,quadratic_smul]
    field_simp
  have hu : U (s*ℓ^2) (ℓ⁻¹ • x) u = U s x u := by simp only [Source.Motion.U,Source.Motion.D,he]
  rw [lengthLog,lengthLog,hu,smul_comm _ (ℓ⁻¹),smul_comm u (ℓ⁻¹),← smul_add,
    Source.Motion.D,he]
  rfl

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
