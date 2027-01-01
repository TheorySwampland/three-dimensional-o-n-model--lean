module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Germ
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar chord window is a translated smooth transition applied
to a ratio of normalized quadratic polynomials. The translation can
be clipped locally without changing any derivative. -/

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

def clamp (d : ℝ) := max (-2) (min d 2)

theorem clamp_le (d : ℝ) : ‖clamp d‖ ≤ 2 := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩

theorem clamp_eq (d z : ℝ) (hz : |z| ≤ 1) :
    smoothTransition (clamp d + z) = smoothTransition (d+z) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  unfold clamp
  rcases le_total d (-2) with h|h
  · rw [max_eq_left ((min_le_left ..).trans h),smoothTransition.zero_of_nonpos
      (by linarith only [hu]),smoothTransition.zero_of_nonpos (by linarith only [h,hu])]
  rw [max_eq_right (le_min h (by norm_num))]
  rcases le_total d 2 with he|he
  · rw [min_eq_left he]
  rw [min_eq_right he,smoothTransition.one_of_one_le (by linarith only [hl]),
    smoothTransition.one_of_one_le (by linarith only [he,hl])]

abbrev Ratio := ℝ × Coefficient × Coefficient

def logarithm (d : Coefficient) (x : Point 2) := log (safe (polynomial d x))

def transition (d : Ratio) (v : Point 2) :=
  smoothTransition (d.1 + (logarithm d.2.1 v-logarithm d.2.2 v))

theorem logarithm_regular : ContDiff ℝ ∞ (Function.uncurry logarithm) :=
  (safe_regular.comp polynomial_regular).log fun _ => (safe_pos _).ne'

theorem transition_regular : ContDiff ℝ ∞ (Function.uncurry transition) := by
  have h (d : Ratio × Point 2 → Coefficient) (hd : ContDiff ℝ ∞ d) :
      ContDiff ℝ ∞ (fun v => logarithm (d v) v.2) :=
    by
      change ContDiff ℝ ∞ (Function.uncurry logarithm ∘ fun v : Ratio × Point 2 => (d v,v.2))
      exact logarithm_regular.comp (hd.prodMk contDiff_snd)
  exact smoothTransition.contDiff.comp ((contDiff_fst.comp contDiff_fst).add
    ((h (fun v => v.1.2.1) (by fun_prop)).sub (h (fun v => v.1.2.2) (by fun_prop))))

theorem transition_eq {a : ℝ} (ha : 0 < a) (d : ℝ) (p q : Coefficient) :
    transition (clamp (d+log a),p,q) =ᶠ[𝓝 0] fun v =>
      Source.Cap.gate d (a*polynomial p v/polynomial q v) := by
  have hc : Continuous (fun v => |logarithm p v-logarithm q v|) :=
    ((logarithm_regular.continuous.uncurry_left p).sub
      (logarithm_regular.continuous.uncurry_left q)).abs
  have hl : |logarithm p 0-logarithm q 0| < 1 := by
    simp only [logarithm,polynomial_zero,sub_self,abs_zero,zero_lt_one]
  filter_upwards [safe_local p,safe_local q,hc.continuousAt.eventually (gt_mem_nhds hl)]
    with v hp hq h
  change smoothTransition (clamp _ + (logarithm p v-logarithm q v)) = _
  rw [clamp_eq _ _ h.le,Source.Cap.gate,ite_eq_left (div_pos (mul_pos ha hp.2) hq.2),
    log_div (mul_pos ha hp.2).ne' hq.2.ne',log_mul ha.ne' hp.2.ne',logarithm,logarithm,
    hp.1,hq.1]
  congr 1
  ring

theorem fraction_uniform :
    ∃ C ≥ (1:ℝ), ∀ (a d : ℝ) (p q : Coefficient), 0 < a → ‖p‖ ≤ 100 → ‖q‖ ≤ 100 →
      ∀ (x : Point 2) (f : Point 2 → ℝ), ContDiff ℝ ∞ f →
      (∀ v, f (x+v) = Source.Cap.gate d (a*polynomial p v/polynomial q v)) → Budget f x C := by
  obtain ⟨C,hC,h⟩ := uniform transition_regular
  refine ⟨C,hC,?_⟩
  intro a d p q ha hp hq x f hf he
  exact h (clamp (d+log a),p,q)
    (max_le ((clamp_le _).trans (by norm_num)) (max_le hp hq)) x f hf
    ((transition_eq ha d p q).trans (Eventually.of_forall fun v => (he v).symm))

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
