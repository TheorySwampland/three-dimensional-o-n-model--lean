module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Size
import Mathlib.Tactic.Ring

/-! Pointwise and one-cell bounds on the actual lattice potentials.
Both the common translation and the relative translation use the
same outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward (potential pairPotential)
open Ward.Stream (physical soft)

structure Input (b : Spacing) (M : ℕ) (k : ℝ) (f : Site → ℝ) : Prop where
  size : ∀ y, |f y| ≤ k * (b.val * (M:ℝ)^2)
  step : ∀ y v, v ∈ box 1 → |f (y+v) - f y| ≤ k * (b.val*M)

variable {b : Spacing} {M H n : ℕ} {f g : Site → ℝ} {k l : ℝ}

theorem Input.mono (h : Input b M k f) (hl : k ≤ l) : Input b M l f :=
  ⟨fun y => (h.size y).trans (mul_le_mul_of_nonneg_right hl
      (mul_nonneg b.property.le (sq_nonneg _))),
    fun y v hv => (h.step y v hv).trans (mul_le_mul_of_nonneg_right hl
      (mul_nonneg b.property.le (Nat.cast_nonneg _)))⟩

theorem Input.translate (h : Input b M k f) (x : Site) :
    Input b M k (fun y => f (y-x)) := by
  refine ⟨fun y => h.size _,fun y v hv => ?_⟩
  rw [show y+v-x = y-x+v by abel]
  exact h.step _ _ hv

theorem Input.add (hf : Input b M k f) (hg : Input b M l g) :
    Input b M (k+l) (fun y => f y + g y) := by
  refine ⟨fun y => ?_,fun y v hv => ?_⟩
  · rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (hf.size y) (hg.size y))
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf.step _ _ hv) (hg.step _ _ hv))

theorem Input.sum {F : Fin n → Site → ℝ} (h : ∀ i, Input b M 1 (F i)) :
    Input b M n (fun y => ∑ i, F i y) := by
  refine ⟨fun y => ?_,fun y v hv => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i _ => (h i).size y).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_mul]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => (h i).step _ _ hv).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_mul]

theorem potential_input (b : Spacing) {z : Site} (hh : H+2 ≤ M)
    (hz : z ∈ box M) (i j : Fin 3) :
    Input b M 1 (potential b H z i j) := by
  refine ⟨fun y => by rw [one_mul]; exact Ward.Blur.potential_le b hh hz i j y,?_⟩
  intro y v hv
  have h : ‖(y+v-z)-(y-z)‖ ≤ 1 := by
    rw [sub_sub_sub_cancel_right,add_sub_cancel_left]
    simpa only [Nat.cast_one] using mem_box_norm.mp hv
  have he := (norm_le_pi_norm z i).trans (mem_box_norm.mp hz)
  rw [Int.norm_eq_abs] at he
  have hb : 0 < b.val := b.property
  rw [potential,potential,← mul_sub,abs_mul,abs_div,abs_mul,
    abs_of_pos hb,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hb.le) (by norm_num)) (flux_step _ _ h)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

variable {m R : ℕ} {x : Fin n → Site}

theorem word_input (b : Spacing) (p : Layout m H M x) (i j : Fin 3) :
    Input b M (n+3) (Ward.Stream.word b H x i j) := by
  have hh : H+2 ≤ M := by have := p.wide; have := p.outer; omega
  exact (Input.sum (F := fun k => potential b H (x k) i j) (fun k =>
    potential_input b hh (box_le (Nat.div_le_self M 4) (p.center k)) i j)).mono
    (le_add_of_nonneg_right (by norm_num))

theorem pair_input {x : Fin 2 → Site} (b : Spacing) (p : Layout m H M x)
    (ho : 8*R ≤ M) (i j : Fin 3) :
    Input b M (↑(2:ℕ)+3) (pairPotential b R H x i j) := by
  have hr : R+2 ≤ M := by have := p.wide; have := p.outer; omega
  have hh : H+2 ≤ M := by have := p.wide; have := p.outer; omega
  rw [pairPotential]
  split
  · have hw (k : Fin 2) : x k-x 0 ∈ box M :=
      box_le (by omega : 2*(M/4) ≤ M) (sub_mem_double_box (p.center k) (p.center 0))
    have h₀ := potential_input b hr (box_le (Nat.div_le_self M 4) (p.center 0)) i j
    have h₁ := Input.sum (F := fun k => potential b H (x k-x 0) i j)
      (fun k => potential_input b hh (hw k) i j)
    exact (h₀.add (h₁.translate (x 0))).mono (by norm_num)
  exact word_input b p i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
