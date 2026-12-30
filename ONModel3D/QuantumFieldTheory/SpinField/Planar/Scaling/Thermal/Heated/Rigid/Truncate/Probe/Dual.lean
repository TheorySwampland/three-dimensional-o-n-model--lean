module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Tensor

/-! A moment bound on arbitrary signed readings by duality in the labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

private theorem packet_square (hν : Row β ν) (hD : 0 < D) (hr : 1 ≤ r)
    (hR : 2*r+1 ≤ R) (hE : Fits β D r R) (p : ℕ) (i : Fin m → Fin 2)
    (w : (Fin m → Point r) → ℝ) :
    (∫ σ, packet i w σ ^ p ∂(freeCube β R).toMeasure)^2 ≤
      (𝔼 x, w x ^ 2)^p * (budget D (p*m) * (level β r ^ (p*m))^2) := by
  rw [packet_integral]
  refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_
    (expect_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _))
  · simp only [expect_power,← prod_pow]
    exact le_rfl
  refine le_trans ?_ (spin_square hν hD hr hR hE (colors p i))
  exact le_of_eq (Fintype.expect_equiv (flatten p m r) _ _ fun _ => rfl)

theorem read_square {l : Observable → ℝ} (hν : Row β ν) (hD : 0 < D) (hr : 1 ≤ r)
    (hR : 2*r+1 ≤ R) (hE : Fits β D r R) (hp : 0 < p) (he : Even p)
    (hl : Reader β R l) (hb : Strong β p l R N)
    (i : Fin m → Fin 2) (w : (Fin m → Point r) → ℝ) :
    (𝔼 x, w x * l (spin i x)) ^ 2 ≤
      (𝔼 x, w x ^ 2) * budget D (p*m) * (N * level β r ^ m)^2 := by
  rw [← packet_read hl]
  have hc := packet_continuous i w
  have h := hb _ hc ((packet_depends i w).mono (coe_subset.mpr (Cut.box_subset (by omega))))
  have hh := high_wall (β := β) hp (by omega : 0 < R) hc
  simp only [he.pow_abs] at hh
  have hw := expect_nonneg (s := univ) (f := fun x => w x ^ 2) fun _ _ => sq_nonneg _
  have hB := budget_one hD (p*m)
  refine le_of_pow_le_pow_left₀ hp.ne' (mul_nonneg
    (mul_nonneg hw (zero_le_one.trans hB)) (sq_nonneg _)) ?_
  rw [← sq_abs,← pow_mul,mul_comm 2, pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) p)
    (pow_le_pow_left₀ (abs_nonneg _) h p) 2).trans ?_
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (pow_nonneg (high_nonneg ..) _) hh 2).trans
    (packet_square hν hD hr hR hE p i w)) (sq_nonneg _)).trans ?_
  have hB' := le_self_pow₀ hB hp.ne'
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hB' (sq_nonneg _)) (pow_nonneg hw p))
    (sq_nonneg _)).trans_eq ?_
  rw [mul_comm p m,pow_mul]
  ring

theorem tuple_square {l : Observable → ℝ} (hν : Row β ν) (hD : 0 < D) (hr : 1 ≤ r)
    (hR : 2*r+1 ≤ R) (hE : Fits β D r R) (hp : 0 < p) (he : Even p)
    (hl : Reader β R l) (hb : Strong β p l R N) (i : Fin m → Fin 2) :
    (𝔼 x : Fin m → Point r, l (spin i x)^2) ≤ budget D (p*m) * (N * level β r ^ m)^2 := by
  have h := read_square hν hD hr hR hE hp he hl hb i fun x => l (spin i x)
  simp only [← sq] at h
  rcases (expect_nonneg (s := univ) (f := fun x : Fin m → Point r => l (spin i x)^2)
    fun _ _ => sq_nonneg _).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact mul_nonneg (zero_le_one.trans (budget_one hD _)) (sq_nonneg _)
  rw [sq,mul_assoc] at h
  exact le_of_mul_le_mul_left h h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
