module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Height
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The two continuous branches of the circle intersection,
parametrized by the radial distance. The sign is fixed on each
branch and gives an injective label at the middle radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

def point (r d : ℝ) (b : Bool) (t : ℝ) : ℂ :=
  ⟨horizontal r d t, if b then Real.sqrt (square r d t) else -Real.sqrt (square r d t)⟩

def arc (p c : ℂ) (r : ℝ) (b : Bool) (t : ℝ) : ℂ :=
  back p c (point r (dist c p) b t)

variable {b : Bool}

theorem continuous_arc (p c : ℂ) (r : ℝ) (b : Bool) : Continuous (arc p c r b) := by
  unfold arc back point square horizontal
  cases b <;> simp only [Complex.mk_eq_add_mul_I,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem Sides.arc (h : Sides r (dist c p) t ε) (he : 0 < ε) (b : Bool) :
    dist (arc p c r b t) p = r ∧ dist (arc p c r b t) c = t ∧ side p c (arc p c r b t) = b := by
  have hd : 0 < dist c p := by linarith only [h.upper,h.left,he]
  have hr : 0 < r := by linarith only [h.upper,h.right,he]
  have ht : 0 < t := by linarith only [h.left,h.right,he]
  let z := Clearance.arc p c r b t
  have hz : align p c z = point r (dist c p) b t := align_back (dist_pos.mp hd) _
  have hv : ‖align p c z‖^2 = (r * dist c p)^2 := by
    rw [hz,Complex.sq_norm,Complex.normSq_apply]
    have hm := Real.sq_sqrt (h.real he).le
    cases b <;> simp only [point,Bool.false_eq_true,↓reduceIte] <;>
      unfold square at hm ⊢ <;> linarith only [hm]
  have hu : dist z p = r := by
    rw [align_norm] at hv
    exact mul_right_cancel₀ hd.ne' ((sq_eq_sq₀ (by positivity) (by positivity)).mp hv)
  refine ⟨hu,?_,?_⟩
  · have hu' := align_re p c z
    rw [hz,hu] at hu'
    change 2*horizontal r (dist c p) t = _ at hu'
    unfold horizontal at hu'
    change dist z c = _
    exact (sq_eq_sq₀ dist_nonneg ht.le).mp (by linarith only [hu'])
  change decide (0 ≤ (align p c z).im) = b
  rw [hz]
  have hs := Real.sqrt_pos.mpr (h.real he)
  cases b
  · exact decide_eq_false (not_le_of_gt (neg_neg_of_pos hs))
  exact decide_eq_true hs.le

theorem unique (hx : dist x p = r) (hz : dist z p = r) (hc : dist x c = dist z c)
    (hp : c ≠ p) (hb : side p c x = side p c z) : x = z := by
  have he := (chords hx hz hp.symm hb).1
  rw [hc,sub_self,abs_zero,mul_zero] at he
  have hh : dist x z ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left he (dist_pos.mpr hp.symm)
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))

theorem Clear.speed (h : Clear L s a ρ c) (f : Fine s a R)
    (hi : i ∈ L) (hx : dist x i.1 = i.2) (hw : |dist x c-ρ| < a*s)
    (hz : dist z i.1 = i.2) (ht : dist z c = ρ)
    (hb : side i.1 c x = side i.1 c z) :
    dist x z ≤ (8/a)*|dist x c-ρ| := by
  have hs := f.pos
  have ha := f.width
  have hu := mul_pos ha hs
  have v := h.sides hi hx hw (show |ρ-ρ| < a*s by simpa using hu)
  have hd : 0 < dist c i.1 := by linarith only [v.upper,v.left,hu]
  have hr : 0 < i.2 := by linarith only [v.upper,v.right,hu]
  have he := (chords hx hz (dist_pos.mp hd).symm hb).2
  have hl := (v.height hu hz ht).1
  have ht' : 0 < ρ := by linarith only [h.mid.1,hs]
  rw [ht,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg ht'.le)] at he
  have hv : dist x c+ρ ≤ 2*s := by
    linarith only [h.mid.2,(abs_lt.mp hw).2,mul_le_mul_of_nonneg_right f.narrow hs.le,hs]
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  apply (mul_le_mul_iff_left₀ (mul_pos hr hs)).mp
  linarith only [he,mul_le_mul_of_nonneg_left hl (show 0 ≤ dist x z from dist_nonneg),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ i.2*|dist x c-ρ| by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
