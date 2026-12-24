module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Mirror

/-! A short chain for the separated three-point function. If one leg is
farther from the double charge, a bound by the sum of the two magnetic
correlations suffices for the conditional second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence

open StatisticalMechanics.PhaseDiagram Bridge

variable {β : ℝ} [IsBoundaryPhase β]

local notation "μ" => XY.freeState β
local notation "G" => spinTwoPoint μ
local notation "g" => Threshold.axial μ
local notation "K" => Charge.axial μ

variable (β) in
/-- Only the ordinary one-norm to axis comparison is used on the
auxiliary points. -/
def AxisLower : Prop :=
  ∀ {u : ℕ} {z : Site}, (∑ i, (z i).natAbs) ≤ u → g u ≤ G z

private theorem turn (hg : AxisLower β) {p : Site} {h : ℕ} {i k : Fin 3} (hik : i ≠ k)
    (hp : 4*h ≤ (p i).natAbs) :
    fourPoint μ 0 0 p (Pi.single k (h:ℤ)) ≤
      4 * Real.sqrt (K h) * G (Pi.single k (h:ℤ)) := by
  obtain ⟨s,hs,hp'⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (4:ℤ)*h ≤ s * p i := by
    by_cases ht : 0 ≤ p i
    · exact ⟨1,.inl rfl, by omega⟩
    · exact ⟨-1,.inr rfl, by omega⟩
  let m : Site := Pi.single k (h:ℤ)
  let q : Site := Function.update m i (s * (2 * h))
  have hmi : m k = h := Pi.single_eq_same ..
  have hqk : q k = h := (Function.update_of_ne hik.symm _ _).trans hmi
  have hs' : s * q i = 2 * h := by
    rw [show q i = s * (2 * h) from Function.update_self ..]
    rcases hs with rfl | rfl <;> ring
  have hlength : (∑ j, (q j).natAbs) ≤ 3*h := by
    have hv (j : Fin 3) : (q j).natAbs =
        (if j = i then 2*h else 0) + (if j = k then h else 0) := by
      by_cases hj : j = i
      · subst j
        rcases hs with rfl | rfl <;> simp [q,hik] <;> omega
      · by_cases hj' : j = k
        · subst j
          simp [hqk,hik.symm]
        · simp [q,m,hj,hj']
    simp only [hv,Finset.sum_add_distrib]
    simp
    omega
  have h₁ := signed_mirror_bound (β := β) (p := p) (q := q) (h := h) (r := 3*h) i hs
    (by omega) (by omega)
  have h₂ := mirror_bound (β := β) (p := m) (q := q) (h := h) (r := h) k (by omega) (by omega)
  have hq := hg hlength
  have hle : G p ≤ G q := (Threshold.twoPoint_le_axial Threshold.free_boundary p i).trans
    ((Threshold.axial_antitone Threshold.free_boundary (by omega : 3*h ≤ (p i).natAbs)).trans hq)
  have he : G m = g h := Threshold.axial_eq Threshold.free_boundary k h
  rw [← he] at h₂
  have hn : 0 ≤ Real.sqrt (K h) := Real.sqrt_nonneg _
  have hm : 0 < G m := Arm.spinTwoPoint_pos Threshold.beta_pos _
  apply le_of_mul_le_mul_right _ (Arm.spinTwoPoint_pos (Threshold.beta_pos (β := β)) q)
  refine (Arm.origin_triangle Threshold.beta_pos.le p m q).trans ?_
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁' hm.le)
    (mul_le_mul h₂ hle (Arm.spinTwoPoint_pos Threshold.beta_pos p).le (by positivity))).trans_eq ?_
  change _ = 4 * Real.sqrt (K h) * G m * G q
  ring

/-- Link both ends to the same transverse axial point, using two
coordinate mirrors per end. The bound includes radius zero. -/
theorem point_bound_of_axis (hg : AxisLower β) {u v : Site} {h : ℕ}
    (hu : ∃ i, 4*h ≤ (u i).natAbs) (hv : ∃ j, 4*h ≤ (v j).natAbs) :
    fourPoint μ 0 0 u v ≤ 4 * Real.sqrt (K h) * (G u + G v) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hik,hjk⟩ := (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  let m : Site := Pi.single k (h:ℤ)
  apply le_of_mul_le_mul_right _ (Arm.spinTwoPoint_pos (Threshold.beta_pos (β := β)) m)
  refine (Arm.origin_triangle Threshold.beta_pos.le u v m).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right (turn hg hik hi)
    (Arm.spinTwoPoint_pos Threshold.beta_pos v).le)
    (mul_le_mul_of_nonneg_right (turn hg hjk hj)
    (Arm.spinTwoPoint_pos Threshold.beta_pos u).le)).trans_eq ?_
  unfold m
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence
end
