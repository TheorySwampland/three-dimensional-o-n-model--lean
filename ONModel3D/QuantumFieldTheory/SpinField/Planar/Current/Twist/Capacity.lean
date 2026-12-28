module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Finite

/-! A linear phase on the free cylinder has a gradient only in the time
direction. Its Dirichlet cost bounds the mixed response by the cross
section divided by the distance between its two end slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian StatisticalMechanics
open NonGaussian.Threshold (betaChi_pos)
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open LayerBridge.Capacity (cost)

abbrev Edge (R : ℕ) := ↥(internalBonds (standardCylinder R))

/-- Linear interpolation between the two fields on the first and last
slices of the cylinder. -/
def ramp (R : ℕ) (x : ↥(standardCylinder R)) : ℝ := ((x.val 0 : ℝ) + R) / (2 * R)

def timeBonds (R : ℕ) : Finset (Edge R) := Finset.univ.filter fun e => e.val.2 = 0

variable {R : ℕ}

theorem time_step (e : Edge R) :
    target e.val 0 = e.val.1 0 + if e.val.2 = 0 then 1 else 0 := by
  simp [target, Pi.single_apply, eq_comm]

theorem card_timeBonds_le (R : ℕ) : (timeBonds R).card ≤ 2 * R * (8 * R + 1) ^ 2 := by
  let Q (i : Fin 3) := if i = 0 then Finset.Ico (-(R : ℤ)) R
    else Finset.Icc (-((4 * R : ℕ) : ℤ)) (4 * R : ℕ)
  have ht : (timeBonds R).card ≤ (Fintype.piFinset Q).card := by
    apply Finset.card_le_card_of_injOn (fun e => e.val.1)
    · intro e he
      obtain ⟨hx, hy⟩ := mem_internal.mp e.property
      obtain ⟨hx', h₁⟩ := Finset.mem_filter.mp hx
      have h₂ := (Finset.mem_filter.mp hy).2
      rw [time_step, ite_eq_left (Finset.mem_filter.mp he).2] at h₂
      refine Fintype.mem_piFinset.mpr fun i => ?_
      dsimp only [Q]
      by_cases hi : i = 0
      · rw [ite_eq_left hi, hi, Finset.mem_Ico]
        rw [abs_le] at h₁ h₂
        omega
      · rw [ite_eq_right hi]
        exact Fintype.mem_piFinset.mp hx' i
    · intro e he e' he' h
      exact Subtype.ext (Prod.ext h ((Finset.mem_filter.mp he).2.trans
        (Finset.mem_filter.mp he').2.symm))
  have h₁ : (Finset.Ico (-(R : ℤ)) R).card = 2 * R := by rw [Int.card_Ico]; omega
  have h₂ : (Finset.Icc (-((4 * R : ℕ) : ℤ)) (4 * R : ℕ)).card = 8 * R + 1 := by
    rw [Int.card_Icc]
    omega
  refine ht.trans_eq ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  simp only [Q, ite_true, one_ne_zero, ite_false, show (2 : Fin 3) ≠ 0 by decide, h₁, h₂]
  ring

theorem ramp_top (hR : 1 ≤ R) (x : ↥(standardCylinder R)) :
    ramp R x * face _ R x = face _ R x := by
  by_cases hx : x.val 0 = R
  · have h : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have he : ramp R x = 1 := by
      rw [ramp, hx, Int.cast_natCast, ← two_mul, div_self (by positivity)]
    rw [he, one_mul]
  · simp [face, hx]

theorem ramp_bottom (x : ↥(standardCylinder R)) :
    ramp R x * face _ (-(R : ℤ)) x = 0 := by
  by_cases hx : x.val 0 = -(R : ℤ)
  · simp [ramp, hx]
  · simp [face, hx]

theorem ramp_step (e : Edge R) :
    ramp R ((graph (standardCylinder R)).right e) -
      ramp R ((graph (standardCylinder R)).left e) =
      if e.val.2 = 0 then 1 / (2 * R : ℝ) else 0 := by
  change ((target e.val 0 : ℝ) + R) / (2 * R) - ((e.val.1 0 : ℝ) + R) / (2 * R) = _
  rw [time_step]
  split <;> push_cast <;> ring

/-- The capacity bound with the true area of the section. -/
theorem standard_le_area (hR : 1 ≤ R) :
    standardCurvature R ≤ betaChi * (8 * R + 1 : ℝ) ^ 2 / (2 * R) := by
  let G := graph (standardCylinder R)
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  rw [standard_eq]
  refine (Stiffness.Slab.kernel_capacity (N := 2) (i := 0) (j := 1)
    (u := G.left) (v := G.right) (by decide) G.nonneg (ramp_top hR) ramp_bottom).trans ?_
  let c := betaChi * (1 / (2 * R : ℝ)) ^ 2
  have hc : 0 ≤ c := mul_nonneg betaChi_pos.le (sq_nonneg _)
  have he (e : Edge R) :
      G.coupling e * (ramp R (G.left e) - ramp R (G.right e)) ^ 2 =
        if e.val.2 = 0 then c else 0 := by
    rw [sub_sq_comm, ramp_step]
    split
    · rfl
    · simp
  simp only [cost, he, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_timeBonds_le R)) hc).trans_eq ?_
  push_cast
  unfold c
  field_simp

/-- The linear bound applies also below the first radius where a magnetic
screening test is available. -/
theorem standard_le_linear (hR : 1 ≤ R) :
    standardCurvature R ≤ (81 / 2 * betaChi) * R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h : (0 : ℝ) < R := zero_lt_one.trans_le hR'
  refine (standard_le_area hR).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hb := betaChi_pos
  have hw : 8 * (R : ℝ) + 1 ≤ 9 * R := by linarith only [hR']
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hb.le).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
