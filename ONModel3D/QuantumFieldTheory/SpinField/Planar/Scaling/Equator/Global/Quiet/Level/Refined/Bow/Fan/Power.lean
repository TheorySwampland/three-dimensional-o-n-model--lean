module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Basic

/-! At an incidence point compare signed powers to a reference
circle. The oscillation of the difference only uses the displacement
of the centres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric
open scoped RealInnerProductSpace

def power (c : ℂ) (ρ : ℝ) (x : ℂ) := ρ^2 - dist x c ^ 2

theorem power_pos {c x : ℂ} {ρ : ℝ} (hr : 0 < ρ) :
    0 < power c ρ x ↔ x ∈ ball c ρ := by
  rw [power,sub_pos,sq_lt_sq₀ dist_nonneg hr.le,mem_ball]

theorem power_compare {c b t : ℂ} {r h : ℝ} (ht : dist t b = r)
    (hc : dist c b ≤ h) (s : ℝ) (x : ℂ) :
    |power c s x - power b r x - power c s t| ≤ 2*h*dist x t := by
  have hh : power c s x - power b r x - power c s t = 2 * ⟪c-b,x-t⟫ := by
    rw [← ht]
    simp only [power,dist_eq_norm,norm_sub_sq_real,inner_sub_left,inner_sub_right,
      real_inner_comm c x,real_inner_comm b x,real_inner_comm c t,real_inner_comm b t]
    ring
  rw [hh,abs_mul,abs_of_pos two_pos,mul_assoc,dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (by rwa [← dist_eq_norm]) (norm_nonneg _))) two_pos.le

def Test (D : Set ℝ) (f : (ℝ → Prop) → Prop) :=
  ∀ {P Q : ℝ → Prop}, (∀ u ∈ D, P u → Q u) → f P → f Q

def Meets (f : (ℝ → Prop) → Prop) (c : ℝ → ℂ) (s : ℝ) (t : ℂ) :=
  (¬f (fun u => 0 < power (c u) s t)) ∧ f (fun u => 0 ≤ power (c u) s t)

variable {D : Set ℝ} {f : (ℝ → Prop) → Prop} {c : ℝ → ℂ}
    {b t x : ℂ} {s r h : ℝ}

theorem Meets.high (hm : Meets f c s t) (hf : Test D f) (ht : dist t b = r)
    (hc : ∀ u ∈ D, dist (c u) b ≤ h) {w : ℝ} (hx : f (fun u => w < power (c u) s x)) :
    w < power b r x + 2*h*dist x t := by
  by_contra! ha
  refine hm.1 (hf ?_ hx)
  intro u hu hy
  linarith only [hy,ha,(abs_le.mp (power_compare ht (hc u hu) s x)).2]

theorem Meets.low (hm : Meets f c s t) (hf : Test D f) (ht : dist t b = r)
    (hc : ∀ u ∈ D, dist (c u) b ≤ h) {w : ℝ} (hx : ¬f (fun u => w < power (c u) s x)) :
    power b r x ≤ w + 2*h*dist x t := by
  by_contra! ha
  refine hx (hf ?_ hm.2)
  intro u hu hy
  linarith only [hy,ha,(abs_le.mp (power_compare ht (hc u hu) s x)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
