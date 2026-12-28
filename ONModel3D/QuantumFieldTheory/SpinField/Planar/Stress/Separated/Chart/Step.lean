module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Difference
public import Mathlib.Analysis.Complex.Schwarz

/-!
# A lattice difference in a bounded holomorphic chart

Use the Schwarz estimate on a translated half ball. The approximating
function is differentiated by the same physical difference as the word.
Only the nodal interpolation error is amplified by the inverse spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Metric Filter QFTInfra.Foundation
open scoped Topology

namespace Difference

variable {n : ℕ}

/-- The complex coordinates of a lattice offset in physical units. -/
def offsetPoint (a : Spacing) (q : Fin n → Site) : ComplexConfig 2 n :=
  fun i d => (a.val : ℂ) * q i d

theorem offsetPoint_zero (a : Spacing) : offsetPoint a (0 : Fin n → Site) = 0 := by
  funext i d
  simp [offsetPoint]

theorem offsetPoint_add (a : Spacing) (q q' : Fin n → Site) :
    offsetPoint a (q + q') = offsetPoint a q + offsetPoint a q' := by
  funext i d
  simp [offsetPoint, mul_add]

theorem offsetPoint_step_norm (a : Spacing) (p : Fin n × Fin 3) :
    ‖offsetPoint a (step p)‖ = a.val := by
  have he : offsetPoint a (step p) = Pi.single p.1 (Pi.single p.2 (a.val : ℂ)) := by
    funext i d
    by_cases hi : i = p.1 <;> by_cases hd : d = p.2 <;>
      simp [offsetPoint, step, hi, hd]
  rw [he, Pi.norm_single, Pi.norm_single, Complex.norm_real, Real.norm_eq_abs, abs_of_pos a.property]

/-- Approximate the lattice function at every offset inside the physical
ball by a single bounded holomorphic function. -/
def HasChart (a : Spacing) (F : (Fin n → Site) → ℝ) (x : Fin n → Site) (r M ε : ℝ) : Prop :=
  ∃ P : ComplexConfig 2 n → ℂ, DifferentiableOn ℂ P (ball 0 r) ∧
    (∀ z ∈ ball 0 r, ‖P z‖ ≤ M) ∧
    ∀ q : Fin n → Site, offsetPoint a q ∈ ball 0 r →
      ‖(F (x + q) : ℂ) - P (offsetPoint a q)‖ ≤ ε

variable {a : Spacing} {F : (Fin n → Site) → ℝ} {x : Fin n → Site} {r M ε : ℝ}

theorem HasChart.bound (h : HasChart a F x r M ε) (hr : 0 < r) : |F x| ≤ M + ε := by
  obtain ⟨P, _, hP, he⟩ := h
  have hb := he 0 (by rw [offsetPoint_zero]; exact mem_ball_self hr)
  rw [offsetPoint_zero, add_zero] at hb
  have hh := (norm_le_norm_sub_add (F x : ℂ) (P 0)).trans (add_le_add hb (hP _ (mem_ball_self hr)))
  rwa [Complex.norm_real, Real.norm_eq_abs, add_comm ε] at hh

/-- The next chart is bounded independently of the spacing. -/
theorem HasChart.next (h : HasChart a F x r M ε) (ha : a.val < r / 2)
    (p : Fin n × Fin 3) : HasChart a (fun y => (F (y + step p) - F y) / a.val) x
      (r / 2) (2 * M / (r / 2)) ((2 / a.val) * ε) := by
  obtain ⟨P, hd, hb, he⟩ := h
  let δ := offsetPoint a (step p)
  have hδ : ‖δ‖ = a.val := offsetPoint_step_norm a p
  have hsub : ball (0 : ComplexConfig 2 n) (r / 2) ⊆ ball 0 r :=
    ball_subset_ball (by linarith only [show 0 < r / 2 from a.property.trans ha])
  have hinner {z : ComplexConfig 2 n} (hz : z ∈ ball 0 (r / 2)) : ball z (r / 2) ⊆ ball 0 r :=
    ball_subset_ball' (by linarith only [mem_ball.mp hz])
  have hshift (z : ComplexConfig 2 n) : z + δ ∈ ball z (r / 2) := by
    rw [mem_ball, dist_self_add_left, hδ]
    exact ha
  refine ⟨fun z => (P (z + δ) - P z) / a.val, ?_, ?_, ?_⟩
  · have htrans : DifferentiableOn ℂ (fun z => P (z + δ)) (ball 0 (r / 2)) :=
      hd.comp (differentiable_id.add_const δ).differentiableOn (fun z hz => hinner hz (hshift z))
    simp only [div_eq_mul_inv]
    exact (htrans.fun_sub (hd.mono hsub)).mul_const _
  · intro z hz
    have hmap : Set.MapsTo P (ball z (r / 2)) (closedBall (P z) (2 * M)) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb _ (hinner hz hy)) (hb _ (hsub hz)))
    have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (hd.mono (hinner hz)) hmap (hshift z)
    rw [dist_self_add_left, hδ, dist_eq_norm] at hh
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos a.property,
      div_le_iff₀ a.property]
    exact hh
  intro q hq
  have hq' := he (q + step p) (by rw [offsetPoint_add]; exact hinner hq (hshift _))
  rw [offsetPoint_add, ← add_assoc] at hq'
  rw [Complex.ofReal_div, Complex.ofReal_sub, ← sub_div, sub_sub_sub_comm, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos a.property, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right a.property, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hq' (he q (hsub hq)))

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
