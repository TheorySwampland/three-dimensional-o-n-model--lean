module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One removal depends only on the lattice readings, the current
radius and the curl error. No rate or amplitude is used to choose it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

variable {ν : Grid.Law} {V : Fin 3 → Observable} {R x y B e δ C : ℝ} {A Z : Observable}

theorem removal (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hB : 0 < B) (hx : 4 ≤ shell R x) (h : Scaled ν (shell R x) B δ C)
    (hV : ∀ i, Reading ν (shell R x / 2) (V i)) (hp : Polar V)
    (he : 0 ≤ e) (hc : Curled (shell R x) V e) (hA : Form ν R x A) :
    ∃ Z : Observable, Form ν R x Z ∧
      prediction Z ⌊shell R x⌋₊ ≤ C * m (shell R x) (defect R V A) ∧
      m (shell R (x + log B)) (defect R V (correct x A Z)) ≤
        B ^ (-4-4*δ) * m (shell R x) (defect R V A) + C * e := by
  have hs : Polar (defect R V A) := hp.add ((hA.scalar.grad R).smul _)
  obtain ⟨Z,hZ,hσ,h₁,h₂⟩ := h.remove _ (hA.defect_reading hν hx hV) hs _ he (defect_curled hc A)
  refine ⟨Z,⟨hσ,hZ⟩,(le_add_of_nonneg_right (m_nonneg ..)).trans h₁,?_⟩
  rw [shell_step hB,defect_step hR]
  exact h₂

theorem grad_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hx : 4 ≤ shell R x) (hV : ∀ i, Reading ν (shell R x / 2) (V i)) (hA : Form ν R x A) :
    m (shell R x) (grad (shell R x) A) ≤
      3 * exp x * (m (shell R x) (defect R V A) + m (shell R x) V) := by
  rw [grad_defect hR V,m_smul,abs_of_pos (by positivity : 0 < 3*exp x)]
  exact mul_le_mul_of_nonneg_left
    (m_sub_le (fun i => (hA.defect_reading hν hx hV i).bounded)
      (fun i => (hV i).bounded) _) (by positivity)

/-- The scalar comparison applies to the old primitive. Only a rough
comparison is needed for the newly added correction. -/
theorem correction_bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hB : 0 < B) (hC : 0 ≤ C) (hx : 4 ≤ shell R x) (h : Scaled ν (shell R x) B δ C)
    (hV : ∀ i, Reading ν (shell R x / 2) (V i)) (hA : Form ν R x A) (hZ : Form ν R x Z)
    (hz : prediction Z ⌊shell R x⌋₊ ≤ C * m (shell R x) (defect R V A))
    (hc : prediction Z ⌊shell R (x+log B)⌋₊ ≤ C * prediction Z ⌊shell R x⌋₊) :
    let Y := m (shell R x) (defect R V A)
    prediction (correct x A Z) ⌊shell R (x+log B)⌋₊ ≤
      B ^ (-6:ℝ) * prediction A ⌊shell R x⌋₊ + C * (3 * exp x * (Y + m (shell R x) V)) +
        3 * exp x * (C * (C * Y)) := by
  intro Y
  have ha := h.scalar A (hA.localize.mono (by linarith only [hx]))
  rw [← shell_step hB R x] at ha
  have hu := prediction_add_le hA.localize.bounded
    (hZ.localize.bounded.smul (-(3 * exp x))) ⌊shell R (x+log B)⌋₊
  rw [prediction_smul,abs_neg,abs_of_pos (by positivity : 0 < 3 * exp x),neg_smul,← sub_eq_add_neg] at hu
  exact hu.trans (add_le_add
    (ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (grad_bound hν hR hx hV hA) hC)))
    (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hz hC)) (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
