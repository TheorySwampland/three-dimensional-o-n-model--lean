module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compact

/-! One antisymmetric pair of magnetic components. The first spin is at the
negative end of the axis. A dilation about the center moves both ends and all
spectators, and the pair has total dimension two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Geometry
open Filter MeasureTheory
open scoped Topology

variable {K : Kernel 2} {Δ B h r t : ℝ} {v p : Point 2} {n : ℕ}

/-- The factor of a determinant at half-width h. -/
def strength (Δ B h : ℝ) : ℝ := (2 * h) ^ (2 * Δ - 2) / (8 * Real.pi * B)

/-- The two ends of the pair, followed by the spectators. -/
def ends (h : ℝ) (v p : Point 2) (y : Config 2 n) : Config 2 (n + 2) :=
  Fin.cons (p - h • v) (Fin.cons (p + h • v) y)

/-- The two pair components, followed by the spectator components. -/
def word (i j : Fin 2) (l : Fin n → Fin 2) : Fin (n + 2) → Fin 2 :=
  Fin.cons i (Fin.cons j l)

/-- The normalized determinant of two spins at p − hv and p + hv. -/
def pair (K : Kernel 2) (Δ B h : ℝ) (v p : Point 2) (l : Fin n → Fin 2)
    (y : Config 2 n) : ℝ :=
  strength Δ B h *
    (K (n + 2) (word 0 1 l) (ends h v p y) - K (n + 2) (word 1 0 l) (ends h v p y))

theorem strength_mul (Δ B : ℝ) (hr : 0 < r) (hh : 0 < h) :
    strength Δ B (r * h) = r ^ (2 * Δ - 2) * strength Δ B h := by
  rw [strength, strength, mul_left_comm (2 : ℝ) r h,
    Real.mul_rpow hr.le (mul_nonneg (by norm_num) hh.le)]
  ring

theorem ends_injective (hh : 0 < h) (hv : radius v = 1) {y : Config 2 n}
    (hy : Function.Injective y) (hd : ∀ i, h < radius (y i - p)) :
    Function.Injective (ends h v p y) := by
  have hv' : v ≠ 0 := by
    rintro rfl
    norm_num [radius] at hv
  have hu : h • v ≠ 0 := smul_ne_zero hh.ne' hv'
  have hm : radius (h • v) = h := by rw [radius_smul hh.le, hv, mul_one]
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hy⟩⟩
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      intro he
      refine hu (self_eq_neg.mp ?_)
      have hs := congrArg (fun w => w - p) he
      simpa using hs
    · rw [Fin.cons_succ]
      intro he
      have hj := hd j
      rw [he, sub_sub_cancel_left, radius_neg, hm] at hj
      exact hj.false
  · rintro ⟨j, he⟩
    have hj := hd j
    rw [he, add_sub_cancel_left, hm] at hj
    exact hj.false

/-- Moving the center and dilating every coordinate changes only the power
of the unit length. -/
theorem move_pair (hk : Conformal K Δ) (hr : 0 < r) (hh : 0 < h) (hv : radius v = 1)
    (B : ℝ) (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, h < radius (y i)) (p : Point 2) :
    pair K Δ B (r * h) v p l (fun i => r • y i + p) =
      r ^ (-(n : ℝ) * Δ - 2) * pair K Δ B h v 0 l y := by
  have hi : Function.Injective (ends h v 0 y) :=
    ends_injective hh hv hy fun i => by rw [sub_zero]; exact hd i
  have hp : ends (r * h) v p (fun i => r • y i + p) =
      fun i => r • (1 : Stress.Tensor).mulVec (ends h v 0 y i) + p := by
    funext i
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun _ => ?_) a) i
    · simp only [ends, Fin.cons_zero, Matrix.one_mulVec, zero_sub, smul_neg, smul_smul]
      abel
    · simp only [ends, Fin.cons_succ, Fin.cons_zero, Matrix.one_mulVec, zero_add, smul_smul]
      abel
    · simp only [ends, Fin.cons_succ, Matrix.one_mulVec]
  have hs (a : Fin (n + 2) → Fin 2) := (hk (n + 2) a _ hi).1 1 p r (by simp) hr
  have he : r ^ (-(n : ℝ) * Δ - 2) = r ^ (2 * Δ - 2) * r ^ (-((n + 2 : ℕ) : ℝ) * Δ) := by
    rw [← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have h₀ := hs (word 0 1 l)
  have h₁ := hs (word 1 0 l)
  unfold pair
  rw [hp, strength_mul Δ B hr hh, he]
  linear_combination r ^ (2 * Δ - 2) * strength Δ B h * (h₀ - h₁)

/-- Bring the center to the origin and choose the unit of length. -/
theorem normalized_pair (hk : Conformal K Δ) (hr : 0 < r) (hh : 0 < h) (hh' : r * h < 1)
    (hv : radius v = 1) (B : ℝ) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (Stress.Insertion.Radial.magnify r (p, y) i)) :
    pair K Δ B h v p l y = r⁻¹ ^ (-(n : ℝ) * Δ - 2) *
      pair K Δ B (r * h) v 0 l (Stress.Insertion.Radial.magnify r (p, y)) := by
  have he := move_pair hk (inv_pos.mpr hr) (mul_pos hr hh) hv B l
    (Stress.Insertion.Radial.magnify_injective hr (p := (p, y)) hy)
    (fun i => hh'.trans (hd i)) p
  simpa only [Stress.Insertion.Radial.magnify, inv_mul_cancel_left₀ hr.ne',
    inv_smul_smul₀ hr.ne', sub_add_cancel] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
