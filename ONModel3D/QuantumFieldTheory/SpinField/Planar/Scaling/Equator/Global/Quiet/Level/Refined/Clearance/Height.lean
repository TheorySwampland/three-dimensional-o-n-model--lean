module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the selected annulus the triangle of centers has a
quantitative margin on each side. Heron's identity controls the
height relative to both the support and the radial axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

structure Sides (r d t ε : ℝ) : Prop where
  upper : ε ≤ r+d-t
  right : ε ≤ r+t-d
  left : ε ≤ d+t-r

theorem Clear.sides (h : Clear L s a ρ c) (hi : i ∈ L)
    (hx : dist x i.1 = i.2) (hw : |dist x c-ρ| < a*s)
    (ht : |t-ρ| < a*s) : Sides i.2 (dist c i.1) t (a*s) := by
  have h₁ := h.edge i hi 0
  have h₂ := h.edge i hi 1
  have h₃ := h.edge i hi 2
  simp only [endpoint,dist_comm i.1 c] at h₁ h₂ h₃
  have h₄ := dist_triangle x c i.1
  have h₅ := dist_triangle x i.1 c
  have h₆ := dist_triangle c x i.1
  rw [dist_comm i.1 c] at h₅
  rw [dist_comm c x] at h₆
  constructor
  · rcases le_abs.mp h₁ with h'|h' <;>
      linarith only [hx,abs_lt.mp hw,abs_lt.mp ht,h₅,h']
  · rcases le_abs.mp h₂ with h'|h' <;>
      linarith only [hx,abs_lt.mp hw,abs_lt.mp ht,h₆,h']
  rcases le_abs.mp h₃ with h'|h' <;>
    linarith only [hx,abs_lt.mp hw,abs_lt.mp ht,h₄,h']

def horizontal (r d t : ℝ) : ℝ := (r^2+d^2-t^2)/2

def square (r d t : ℝ) : ℝ := (r*d)^2 - (horizontal r d t)^2

theorem Sides.bound (h : Sides r d t ε) (he : 0 < ε) :
    (r*ε)^2 ≤ 4*square r d t := by
  have hr : 0 < r := by linarith only [h.upper,h.right,he]
  have hu : r ≤ r+d+t := by linarith only [h.left,hr,he]
  have hw : r*ε ≤ (r+d-t)*(r+t-d) := by
    rcases le_total t d with ht|ht
    · exact mul_le_mul (by linarith only [ht]) h.right he.le (he.le.trans h.upper)
    exact (mul_comm r ε).trans_le
      (mul_le_mul h.upper (by linarith only [ht]) hr.le (he.le.trans h.upper))
  calc
    (r*ε)^2 = r*(r*ε)*ε := by ring
    _ ≤ (r+d+t)*((r+d-t)*(r+t-d))*(d+t-r) :=
      mul_le_mul (mul_le_mul hu hw (by positivity) (hr.le.trans hu)) h.left
        he.le (mul_nonneg (hr.le.trans hu) ((show 0 ≤ r*ε by positivity).trans hw))
    _ = _ := by unfold square horizontal; ring

theorem Sides.swap (h : Sides r d t ε) : Sides d r t ε :=
  ⟨by linarith only [h.upper],h.left,h.right⟩

theorem Sides.real (h : Sides r d t ε) (he : 0 < ε) : 0 < square r d t := by
  have hr : 0 < r := by linarith only [h.upper,h.right,he]
  linarith only [h.bound he,show 0 < (r*ε)^2 by positivity]

theorem Sides.height (h : Sides r (dist c p) t ε) (he : 0 < ε)
    (hz : dist z p = r) (ht : dist z c = t) :
    r*ε ≤ 2*|(align p c z).im| ∧ dist c p*ε ≤ 2*|(align p c z).im| := by
  have hi : (align p c z).re = horizontal r (dist c p) t := by
    have hu := align_re p c z
    rw [hz,ht] at hu
    unfold horizontal
    linarith only [hu]
  have hv : square r (dist c p) t = (align p c z).im^2 := by
    rw [square,← hi,← hz,← align_norm,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hr := h.bound he
  have hd := h.swap.bound he
  rw [show square (dist c p) r t = square r (dist c p) t by unfold square horizontal; ring] at hd
  rw [hv] at hr hd
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [mul_pow,mul_pow,sq_abs] <;> linarith only [hr,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
