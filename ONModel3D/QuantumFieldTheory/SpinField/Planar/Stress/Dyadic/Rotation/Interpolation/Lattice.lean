module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Interpolation.Tensor
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Lattice samples centred at an arbitrary configuration -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation

open Chart (node)

def offset (R x : ℝ) := (⌊R*x⌋:ℝ)/R - x
def lattice (R x : ℝ) (j : ℕ) := ⌊R*x⌋ + (j:ℤ)

variable {R : ℝ} {j m : ℕ}

theorem node_offset (R x : ℝ) (j : ℕ) :
    node (offset R x) R⁻¹ j = (((lattice R x j:ℝ)/R-x:ℝ):ℂ) := by
  unfold node offset lattice
  push_cast
  ring

theorem norm_node_offset (hR : 0 < R) (x : ℝ) (hm : 0 < m) (hj : j ≤ m) :
    ‖node (offset R x) R⁻¹ j‖ ≤ m*R⁻¹ := by
  rw [node, Complex.norm_real, Real.norm_eq_abs]
  have h₁ := Int.floor_le (R*x)
  have h₂ := Int.lt_floor_add_one (R*x)
  have h₃ : (j:ℝ) ≤ m := by exact_mod_cast hj
  have h₄ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold offset
  apply abs_le.mpr
  constructor <;> field_simp
  · linarith only [h₂, h₄, Nat.cast_nonneg (α:=ℝ) j]
  · linarith only [h₁, h₃]

theorem sample {ι : Type} [Fintype ι] {t q M E s : ℝ}
    (hR : 0 < R) (hm : 0 < m) (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hs : (m:ℝ) / R ≤ q*t) (hts : 2*t ≤ s)
    (x : ι → ℝ) (F : (ι → ℂ) → ℂ) (hf : Differentiable ℂ F)
    (hb : ∀ z : ι → ℂ, (∀ i, ‖z i - (x i : ℂ)‖ ≤ s) → ‖F z‖ ≤ M)
    (hg : ∀ p : ι → ℤ, (∀ i, |(p i:ℝ) / R - x i| ≤ s) → ‖F (fun i => (p i:ℂ) / R)‖ ≤ E) :
    ‖F (fun i => (x i:ℂ))‖ ≤ Real.exp (5*m) ^ Fintype.card ι * E +
      Fintype.card ι * Real.exp (5*m) ^ Fintype.card ι * (4 * M * q^m) := by
  let X : ι → ℂ := fun i => (x i:ℂ)
  let G (z : ι → ℂ) := F (z+X)
  have hG : Differentiable ℂ G := hf.comp (differentiable_id.add_const X)
  have hB (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 2*t) : ‖G z‖ ≤ M := by
    refine hb _ (fun i => ?_)
    simp only [Pi.add_apply, X, add_sub_cancel_right]
    exact (hz i).trans hts
  rw [div_eq_mul_inv] at hs
  have hL (z : ι → ℂ) (hz : ∀ i, ∃ j ≤ m, z i = node (offset R (x i)) R⁻¹ j) :
      ‖G z‖ ≤ E := by
    choose j hj he using hz
    let p (i : ι) := lattice R (x i) (j i)
    have hnode (i : ι) : z i = (((p i:ℝ)/R - x i : ℝ):ℂ) :=
      (he i).trans (node_offset _ _ _)
    have hp (i : ι) : |(p i:ℝ)/R - x i| ≤ s := by
      have ht' : ‖z i‖ ≤ s := by
        rw [he i]
        exact (norm_node_offset hR _ hm (hj i)).trans
          (hs.trans ((mul_le_mul_of_nonneg_right (by linarith only [hq']) ht.le).trans hts))
      rw [hnode i, Complex.norm_real, Real.norm_eq_abs] at ht'
      exact ht'
    have hu : z + X = fun i => (p i:ℂ) / R := by
      funext i
      rw [Pi.add_apply, hnode i]
      unfold X
      push_cast
      ring
    unfold G
    rw [hu]
    exact hg p hp
  have htensor := tensor ht hq hq' hM hE (inv_pos.mpr hR) hs (fun i => offset R (x i)) G
    hG hB (fun _ _ hj => norm_node_offset hR _ hm hj) hL
  simpa only [G, zero_add, X] using htensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation
end
