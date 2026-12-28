module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Face
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Linarith

/-!
# Supports and separation of the six deletion groups
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open WallGate

/-- Two adjacent planes containing the endpoints of one face group. -/
def faceSites (k m : ℕ) (i : Fin 3) (pos : Bool) : Finset Site :=
  (box (4 * k + 1)).filter fun x =>
    let t := if pos then 4 * (k : ℤ) else -(4 * (k : ℤ)) - 1
    (x i = t ∨ x i = t + 1) ∧ ∀ j : Fin 3, j < i → |x j| + (m : ℤ) ≤ 4 * k

variable {k m r : ℕ} {i j : Fin 3} {pos : Bool} {x y : Site}

theorem face_endpoints (e : LatticeBond) (he : e ∈ face k m i pos) :
    e.1 ∈ faceSites k m i pos ∧ target e ∈ faceSites k m i pos := by
  obtain ⟨he', hi, hv, hj⟩ := mem_face.mp he
  have hm := (Finset.mem_filter.mp he').1
  have hxy : e.1 ∈ box (4 * k + 1) ∧ target e ∈ box (4 * k + 1) := by
    rcases mem_incident.mp hm with h | h
    · exact ⟨Pressure.box_succ _ h, (Pressure.step_mem_box_succ h e.2).1⟩
    · have h' := (Pressure.step_mem_box_succ h e.2).2
      rw [target, add_sub_cancel_right] at h'
      exact ⟨h', Pressure.box_succ _ h⟩
  simp only [faceSites, Finset.mem_filter]
  refine ⟨⟨hxy.1, .inl hv, hj⟩, hxy.2, .inr ?_, ?_⟩
  · simp [target, hi, hv]
  · intro j hl
    simpa [target, hi, Pi.single_eq_of_ne hl.ne] using hj j hl

theorem face_subset (hr : 0 < r) (hk : k ≤ r) (m : ℕ) (i : Fin 3) (pos : Bool) :
    faceSites k m i pos ⊆ box (5 * r) :=
  (Finset.filter_subset _ _).trans (Cut.box_subset (by omega))

theorem face_pos (hx : x ∈ faceSites k m i true) : 4 * (k : ℤ) ≤ x i := by
  have he := (Finset.mem_filter.mp hx).2.1
  simp only [ite_true] at he
  omega

theorem face_neg (hx : x ∈ faceSites k m i false) : x i ≤ -(4 * (k : ℤ)) := by
  have he := (Finset.mem_filter.mp hx).2.1
  simp at he
  omega

theorem face_earlier (hx : x ∈ faceSites k m i pos) (hj : j < i) :
    |x j| + (m : ℤ) ≤ 4 * k := (Finset.mem_filter.mp hx).2.2 j hj

theorem face_flat (k m : ℕ) (i : Fin 3) (pos : Bool) : Door.Flat 2 (faceSites k m i pos) := by
  let t := if pos then 4 * (k : ℤ) else -(4 * (k : ℤ)) - 1
  refine ⟨{(i, t), (i, t + 1)}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro x hx
  rcases (Finset.mem_filter.mp hx).2.1 with h | h
  · exact ⟨(i, t), by simp, h⟩
  · exact ⟨(i, t + 1), by simp, h⟩

private theorem separate_axis (i : Fin 3) (h : (m : ℤ) ≤ |x i - y i|) :
    (m : ℝ) ≤ ‖x - y‖ := by
  refine le_trans ?_ (norm_le_pi_norm (x - y) i)
  rw [Pi.sub_apply, Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast h

private theorem face_dist {neg : Bool} (hx : x ∈ faceSites k m i pos)
    (hy : y ∈ faceSites k m j neg) (h : i < j) : (m : ℝ) ≤ ‖x - y‖ := by
  have hs := face_earlier hy h
  have hi := le_abs_self (y i)
  have hj := neg_le_abs (y i)
  apply separate_axis i
  cases pos
  · exact le_trans (by have := face_neg hx; omega) (neg_le_abs _)
  · exact le_trans (by have := face_pos hx; omega) (le_abs_self _)

theorem face_separated (hm : m ≤ 8 * k) :
    Pairwise fun p q : Fin 3 × Bool => ∀ x ∈ faceSites k m p.1 p.2,
      ∀ y ∈ faceSites k m q.1 q.2, (m : ℝ) ≤ ‖x - y‖ := by
  rintro ⟨i, b⟩ ⟨j, d⟩ h x hx y hy
  dsimp only at hx hy
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact face_dist hx hy hij
  · apply separate_axis i
    cases b <;> cases d
    · exact (h rfl).elim
    · have h₁ := face_neg hx
      have h₂ := face_pos hy
      exact le_trans (by omega) (neg_le_abs _)
    · have h₁ := face_pos hx
      have h₂ := face_neg hy
      exact le_trans (by omega) (le_abs_self _)
    · exact (h rfl).elim
  · rw [norm_sub_rev]
    exact face_dist hy hx hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
