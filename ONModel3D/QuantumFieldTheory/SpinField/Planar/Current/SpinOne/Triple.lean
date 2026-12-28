module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant

/-!
# Classification of the vector three-point function

One inversion puts the two scalars at antipodal positions around the
vector. There a covariant functional sees only the component of the
polarization along the axis. A single number remains.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open QFTInfra.Foundation QFTInfra.CFT Matrix
open Stress.Geometry hiding reflection_apply reflection_symm reflection_orthogonal
open scoped Topology

variable {Δ a : ℝ} {F : Triple} {u v x y b q : Point 2}

theorem Covariant.sub_shape (hF : Covariant Δ F) (a : ℝ) :
    Covariant Δ (fun u x y v => F u x y v - a * shape Δ u x y v) where
  linear h := by
    have h₁ := hF.linear h
    have h₂ := (shape_covariant Δ).linear h
    refine ⟨fun v w => ?_, fun c v => ?_⟩
    · rw [h₁.map_add, h₂.map_add]
      ring
    · rw [h₁.map_smul, h₂.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  similarity h v b Q r hQ hr := by
    rw [hF.similarity h v b Q r hQ hr, (shape_covariant Δ).similarity h v b Q r hQ hr]
    ring
  inversion h hu hx hy v := by
    rw [hF.inversion h hu hx hy v, (shape_covariant Δ).inversion h hu hx hy v]
    ring

theorem Covariant.translate (hF : Covariant Δ F) (h : Apart u x y) (b v : Point 2) :
    F (u + b) (x + b) (y + b) v = F u x y v := by
  simpa using hF.similarity h v b 1 1 (by simp) one_pos

theorem antipodal_apart (hq : q ≠ 0) : Apart 0 q (-q) :=
  ⟨hq.symm, (neg_ne_zero.mpr hq).symm, fun h => hq (self_eq_neg.mp h)⟩

/-- The axial component decides the antipodal functional. -/
theorem Covariant.antipodal_zero (hF : Covariant Δ F)
    (h : F 0 (axis 0) (-axis 0) (axis 0) = 0) (hq : q ≠ 0) (v : Point 2) :
    F 0 q (-q) v = 0 := by
  have he : (axis 0 : Point 2) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [axis] at this
  have hl := hF.linear (antipodal_apart he)
  have hi (i : Fin 3) (hi : i ≠ 0) : F 0 (axis 0) (-axis 0) (axis i) = 0 := by
    let Q : Frame 2 := reflection (axis i)
    have hn : (axis i : Point 2) ≠ 0 := by
      intro h
      have := congrFun h i
      simp [axis] at this
    have hQ : Q.transpose * Q = 1 := Stress.Geometry.reflection_orthogonal hn
    have h₀ : Q.mulVec (axis 0) = axis 0 := by
      rw [show Q.mulVec (axis 0) = _ from reflect _ _]
      simp [axis, hi.symm]
    have h₁ : Q.mulVec (axis i) = -axis i := by
      have hr : radius (axis i : Point 2) = 1 := by simp [axis, radius, Pi.single_apply]
      rw [show Q.mulVec (axis i) = _ from reflect _ _, hr]
      simp [axis]
      module
    have hs := hF.similarity (antipodal_apart he) (axis i) 0 Q 1 hQ one_pos
    simp only [mulVec_zero, smul_zero, add_zero, h₀, h₁, mulVec_neg, one_smul, Real.one_rpow,
      one_mul] at hs
    have hm := hl.map_neg (axis i)
    linarith only [hs, hm]
  have hz (w : Point 2) : F 0 (axis 0) (-axis 0) w = 0 := by
    have hw : w = w 0 • axis 0 + w 1 • axis 1 + w 2 • axis 2 := by
      funext j
      fin_cases j <;> simp [axis]
    rw [hw, hl.map_add, hl.map_add, hl.map_smul, hl.map_smul, hl.map_smul, h,
      hi 1 (by decide), hi 2 (by decide)]
    simp
  have ha : radius (axis 0 : Point 2) = 1 := by simp [axis, radius, Pi.single_apply]
  obtain ⟨Q, hQ, hd'⟩ := UniqueCFT.exists_orthogonal_direction ha hq
  have hd : radius q • Q.mulVec (axis 0) = q := hd'
  have hs := hF.similarity (antipodal_apart he) (Q.transpose.mulVec v) 0 Q _ hQ (radius_pos hq)
  rw [mulVec_mulVec, mul_eq_one_comm.mp hQ, one_mulVec, hz, mul_zero, mulVec_neg, smul_neg,
    hd, mulVec_zero, smul_zero, add_zero, add_zero, add_zero] at hs
  exact hs

/-- A covariant functional that vanishes on antipodal pairs vanishes. -/
theorem vanishes_of_antipodal (hF : Covariant Δ F)
    (hz : ∀ q : Point 2, q ≠ 0 → ∀ v, F 0 q (-q) v = 0) (h : Apart u x y) (v : Point 2) :
    F u x y v = 0 := by
  let X := inversion (x - u)
  let Y := inversion (y - u)
  have hX : inversion X = x - u := inversion_twice _
  have hY : inversion Y = y - u := inversion_twice _
  have hXY : X ≠ Y := fun he => h.outer (sub_left_inj.mp (inversion_injective he))
  let m : Point 2 := (1 / 2 : ℝ) • (X + Y)
  have hm : X + Y = (2 : ℝ) • m := by
    rw [smul_smul]
    norm_num
  by_cases h₀ : m = 0
  · have he : y - u = -(x - u) := by
      rw [← hX, ← hY, ← inversion_neg]
      congr 1
      rw [h₀, smul_zero] at hm
      exact (neg_eq_of_add_eq_zero_right hm).symm
    rw [← hF.translate h (-u) v, add_neg_cancel, ← sub_eq_add_neg, ← sub_eq_add_neg, he]
    exact hz _ (sub_ne_zero.mpr h.left.symm) v
  obtain ⟨w, hwm⟩ : ∃ w, w = -inversion m := ⟨_, rfl⟩
  have hw : w ≠ 0 := by
    rw [hwm]
    exact neg_ne_zero.mpr (inversion_nonzero h₀)
  have hp : w + (x - u) ≠ 0 := by
    intro he
    have h' : x - u = inversion m := 
      (eq_neg_of_add_eq_zero_right he).trans (by rw [hwm, neg_neg])
    have hx' : X = m := inversion_injective (hX.trans h')
    have : (2 : ℝ) • m = m + Y := hm.symm.trans (congrArg (· + Y) hx')
    exact hXY (hx'.trans (by simpa [two_smul] using this))
  have hq : w + (y - u) ≠ 0 := by
    intro he
    have h' : y - u = inversion m := 
      (eq_neg_of_add_eq_zero_right he).trans (by rw [hwm, neg_neg])
    have hy' : Y = m := inversion_injective (hY.trans h')
    have : (2 : ℝ) • m = X + m := hm.symm.trans (congrArg (X + ·) hy')
    exact hXY.symm (hy'.trans (by simpa [two_smul] using this))
  have ht : F w (w + (x - u)) (w + (y - u)) v = F u x y v := by
    have h' := hF.translate h (w - u) v
    rwa [show u + (w - u) = w by abel, show x + (w - u) = w + (x - u) by abel,
      show y + (w - u) = w + (y - u) by abel] at h'
  have ha : Apart w (w + (x - u)) (w + (y - u)) :=
    ⟨fun he => h.left (sub_eq_zero.mp (left_eq_add.mp he)).symm,
      fun he => h.right (sub_eq_zero.mp (left_eq_add.mp he)).symm,
      fun he => h.outer (sub_left_inj.mp (add_left_cancel he))⟩
  have hi := hF.inversion ha hw hp hq v
  rw [ht] at hi
  obtain ⟨p, hpd⟩ : ∃ p, p = inversion (w + (x - u)) - inversion w := ⟨_, rfl⟩
  have hpp : inversion (w + (y - u)) - inversion w = -p := by
    apply inversion_injective
    rw [inversion_neg, hpd, inversion_sub hw hp ha.left, inversion_sub hw hq ha.right,
      add_sub_cancel_left, add_sub_cancel_left]
    have hs : (reflection w).mulVec X + (reflection w).mulVec Y =
        (2 : ℝ) • (radius w ^ 2)⁻¹ • w := by
      rw [← mulVec_add, hm, reflect]
      have hmw : m = -((radius w ^ 2)⁻¹ • w) := by
        change m = -inversion w
        rw [hwm, inversion_neg, inversion_twice, neg_neg]
      have hr := pow_ne_zero 2 (radius_pos hw).ne'
      rw [hmw, dotProduct_smul, dotProduct_neg, dotProduct_smul, ← radius_sq]
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      field_simp
      ring
    have hr := pow_ne_zero 2 (radius_pos hw).ne'
    have hs' := congrArg (radius w ^ 2 • ·) hs
    simp only [smul_add] at hs'
    rw [smul_comm (radius w ^ 2) (2 : ℝ), smul_inv_smul₀ hr, two_smul] at hs'
    change radius w ^ 2 • (reflection w).mulVec Y - w =
      -(radius w ^ 2 • (reflection w).mulVec X - w)
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm]
    exact hs'
  have hn : p ≠ 0 := hpd ▸ sub_ne_zero.mpr (inversion_injective.ne ha.left.symm)
  have hb : F (inversion w) (inversion (w + (x - u))) (inversion (w + (y - u)))
      ((reflection w).mulVec v) = 0 := by
    have hc : Apart (inversion w) (inversion (w + (x - u))) (inversion (w + (y - u))) :=
      ⟨inversion_injective.ne ha.left, inversion_injective.ne ha.right,
        inversion_injective.ne ha.outer⟩
    rw [← hF.translate hc (-inversion w), add_neg_cancel, ← sub_eq_add_neg, ← sub_eq_add_neg,
      hpp, ← hpd]
    exact hz p hn _
  rw [hb] at hi
  have hf : radius w ^ 4 * (radius (w + (x - u)) ^ (2 * Δ) *
      radius (w + (y - u)) ^ (2 * Δ)) ≠ 0 := by
    have h₁ := radius_pos hw
    have h₂ := radius_pos hp
    have h₃ := radius_pos hq
    positivity
  exact (mul_eq_zero.mp hi.symm).resolve_left hf

theorem shape_reference (Δ : ℝ) :
    shape Δ 0 (axis 0) (-axis 0) (axis 0) = 2 / (2 : ℝ) ^ (2 * Δ - 1) := by
  have ha : radius (axis 0 : Point 2) = 1 := by simp [axis, radius, Pi.single_apply]
  rw [shape, sub_zero, sub_zero, inversion_neg, radius_antipodal, radius_neg, inversion, ha]
  norm_num [axis]

/-- The remaining number, read on one antipodal pair. -/
def amplitude (Δ : ℝ) (F : Triple) : ℝ :=
  F 0 (axis 0) (-axis 0) (axis 0) / (2 / (2 : ℝ) ^ (2 * Δ - 1))

theorem Covariant.classify (hF : Covariant Δ F) (h : Apart u x y) (v : Point 2) :
    F u x y v = amplitude Δ F * shape Δ u x y v := by
  have hp : (2 : ℝ) / 2 ^ (2 * Δ - 1) ≠ 0 := by positivity
  have hD := hF.sub_shape (amplitude Δ F)
  refine sub_eq_zero.mp (vanishes_of_antipodal hD (fun q hq w => hD.antipodal_zero ?_ hq w) h v)
  rw [shape_reference, amplitude, div_mul_cancel₀ _ hp, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
