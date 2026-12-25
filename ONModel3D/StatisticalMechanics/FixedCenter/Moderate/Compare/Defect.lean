module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Look
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The defect inequality at one site: the conditional mean of the product of the field
coordinate and an outer coordinate is controlled by the conditional magnetization,
research/critical-state/work/moderate.md, section 1, item 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram

/-- The second-order minor behind the defect inequality. The numbers are the first and
second moments of two coordinates and the second moment `w` along the empty axis. -/
theorem defect_minor {x y d w p₂ q₂ : ℝ} (h0 : 0 ≤ p₂ - w)
    (h : ∀ p q : ℝ, p ^ 2 * p₂ + 2 * (p * q) * d + q ^ 2 * q₂ - (p * x + q * y) ^ 2 ≤
      (p ^ 2 + q ^ 2) * w) :
    d ^ 2 ≤ 2 * x ^ 2 * (w - q₂ + 2 * y ^ 2) ∧ 0 ≤ w - q₂ + y ^ 2 := by
  let A := w - p₂ + x ^ 2
  let B := w - q₂ + y ^ 2
  let C := d - x * y
  have hf (p q : ℝ) : 0 ≤ p ^ 2 * A - 2 * (p * q) * C + q ^ 2 * B := by
    have := h p q
    simp only [A, B, C]
    linarith only [this]
  have hA : 0 ≤ A := by linarith only [hf 1 0]
  have hB : 0 ≤ B := by linarith only [hf 0 1]
  have hC : C ^ 2 ≤ A * B := by
    rcases hB.eq_or_lt with h1 | h1
    · have h2 := hf C (A + 1)
      rw [← h1] at h2 ⊢
      have h3 : C ^ 2 * (A + 2) ≤ 0 := by linarith only [h2]
      have h4 := nonpos_of_mul_nonpos_left h3 (by linarith only [hA])
      rwa [mul_zero]
    · have h2 := hf B C
      have h3 : 0 ≤ B * (A * B - C ^ 2) := by linarith only [h2]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h3 h1)
  have hx : A * B ≤ x ^ 2 * B := mul_le_mul_of_nonneg_right (by
    simp only [A]
    linarith only [h0]) hB
  refine ⟨?_, hB⟩
  have h1 : d = C + x * y := by simp only [C]; ring
  have h2 : 2 * x ^ 2 * (w - q₂ + 2 * y ^ 2) = 2 * (x ^ 2 * B) + 2 * (x * y) ^ 2 := by
    simp only [B]
    ring
  rw [h2, h1]
  linarith only [hC, hx, sq_nonneg (C - x * y)]

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {hab : a ≠ b} {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}
  (h : Easy hab J g U) (u v : E → I) (S : Finset I) (σ : I → Spin N)
include h

/-- The conditional anisotropy between the empty axis and an outer axis. -/
theorem look_minor (hca : c ≠ a) (hcb : c ≠ b) (i : I) :
    look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a * (η i).val c) S σ ^ 2 ≤
        2 * look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a) S σ ^ 2 *
          (look hab (Large.Plane.energy a u v J g U)
            (fun η => (η i).val b ^ 2 - (η i).val c ^ 2) S σ +
              2 * look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val c) S σ ^ 2) ∧
      0 ≤ look hab (Large.Plane.energy a u v J g U)
          (fun η => (η i).val b ^ 2 - (η i).val c ^ 2) S σ +
            look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val c) S σ ^ 2 := by
  have hH := h.continuous_energy u v
  have cc (k : Fin N) := continuous_coord (N := N) i k
  have hsub {F G : (I → Spin N) → ℝ} (hF : Continuous F) (hG : Continuous G) :
      look hab (Large.Plane.energy a u v J g U) (fun η => F η - G η) S σ =
        look hab (Large.Plane.energy a u v J g U) F S σ -
          look hab (Large.Plane.energy a u v J g U) G S σ := by
    have h1 := Record.look_add hab (S := S) (G := fun η => (-1:ℝ) * G η) hH hF
      (continuous_const.mul hG) σ
    rw [Record.look_const_mul] at h1
    simp only [neg_one_mul, ← sub_eq_add_neg] at h1
    exact h1
  have h0 := look_split_nonneg h u v S σ i i
  simp only [← sq] at h0
  rw [hsub (F := fun η => (η i).val a ^ 2) (G := fun η => (η i).val b ^ 2)
    ((cc a).pow 2) ((cc b).pow 2)] at h0
  rw [hsub (F := fun η => (η i).val b ^ 2) (G := fun η => (η i).val c ^ 2)
    ((cc b).pow 2) ((cc c).pow 2)]
  refine defect_minor h0 fun p q => ?_
  have h1 := look_variance_plane_le h u v S σ hca hcb i p q
  have h2 : look hab (Large.Plane.energy a u v J g U)
      (fun η => p * (η i).val a + q * (η i).val c) S σ =
        p * look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a) S σ +
          q * look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val c) S σ := by
    rw [Record.look_add hab hH (F := fun η => p * (η i).val a) (G := fun η => q * (η i).val c)
      (continuous_const.mul (cc a)) (continuous_const.mul (cc c)), Record.look_const_mul,
      Record.look_const_mul]
  have h3 : look hab (Large.Plane.energy a u v J g U)
      (fun η => (p * (η i).val a + q * (η i).val c) ^ 2) S σ =
        p ^ 2 * look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a ^ 2) S σ +
          2 * (p * q) * look hab (Large.Plane.energy a u v J g U)
            (fun η => (η i).val a * (η i).val c) S σ +
          q ^ 2 * look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val c ^ 2) S σ := by
    have h4 : (fun η : I → Spin N => (p * (η i).val a + q * (η i).val c) ^ 2) = fun η =>
        (p ^ 2 * (η i).val a ^ 2 + 2 * (p * q) * ((η i).val a * (η i).val c)) +
          q ^ 2 * (η i).val c ^ 2 := funext fun η => by ring
    rw [h4, Record.look_add hab hH (F := fun η => p ^ 2 * (η i).val a ^ 2 +
        2 * (p * q) * ((η i).val a * (η i).val c)) (G := fun η => q ^ 2 * (η i).val c ^ 2)
      ((continuous_const.mul ((cc a).pow 2)).add (continuous_const.mul ((cc a).mul (cc c))))
      (continuous_const.mul ((cc c).pow 2)),
      Record.look_add hab hH (F := fun η => p ^ 2 * (η i).val a ^ 2)
        (G := fun η => 2 * (p * q) * ((η i).val a * (η i).val c))
        (continuous_const.mul ((cc a).pow 2)) (continuous_const.mul ((cc a).mul (cc c))),
      Record.look_const_mul, Record.look_const_mul, Record.look_const_mul]
  rwa [h2, h3] at h1

/-- The factor of the defect inequality is between zero and one. -/
theorem look_factor (hca : c ≠ a) (hcb : c ≠ b) (i : I) :
    look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val b ^ 2 - (η i).val c ^ 2) S σ +
        2 * look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val c) S σ ^ 2 ∈
      Set.Icc (0:ℝ) 1 := by
  have hH := h.continuous_energy u v
  have cc (k : Fin N) := (continuous_coord (N := N) i k).pow 2
  have h1 := (look_minor h u v S σ hca hcb i).2
  have h2 : look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val c) S σ ^ 2 ≤
      look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val c ^ 2) S σ :=
    Record.convex_look_le hab hH (continuous_coord i c) (φ := fun x => x ^ 2)
      (Even.convexOn_pow even_two) (continuous_pow 2) σ
  have h3 := Record.look_add hab (S := S) hH (F := fun η => (η i).val b ^ 2 - (η i).val c ^ 2)
    (G := fun η => 2 * (η i).val c ^ 2) ((cc b).sub (cc c)) (continuous_const.mul (cc c)) σ
  rw [Record.look_const_mul] at h3
  have h4 (η : I → Spin N) : |(η i).val b ^ 2 - (η i).val c ^ 2 + 2 * (η i).val c ^ 2| ≤ 1 := by
    have h5 : ∑ k, (η i).val k ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq (η i).val
      rwa [norm_eq_of_mem_sphere (η i), one_pow, eq_comm] at h
    have h6 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({b, c} : Finset (Fin N)))
      fun k _ _ => sq_nonneg ((η i).val k)
    rw [Finset.sum_pair hcb.symm, h5] at h6
    rw [abs_of_nonneg (by linarith only [sq_nonneg ((η i).val b), sq_nonneg ((η i).val c)])]
    linarith only [h6]
  have h5 := (abs_le.mp (Record.abs_look_le hab (S := S)
    (F := fun η => (η i).val b ^ 2 - (η i).val c ^ 2 + 2 * (η i).val c ^ 2) hH
    (((cc b).sub (cc c)).add (continuous_const.mul (cc c))) h4 σ)).2
  constructor
  · linarith only [h1, sq_nonneg (look hab (Large.Plane.energy a u v J g U)
      (fun η => (η i).val c) S σ)]
  · linarith only [h2, h3, h5]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
