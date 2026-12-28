module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Arrival

/-! Bound the mixed pressure increment by the transverse response in the complete background field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

def transfer (x y : E → V) (J : E → ℝ) (a b d : V → ℝ) :=
  ∑ i, d i * arrival x y J a b i

variable (x y : E → V) {J : E → ℝ} {a b d : V → ℝ}

omit [Fintype V] in
theorem horizontal_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi/2)) : 0 ≤ horizontal a b t :=
  add_nonneg ha (smul_nonneg (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, ht.1],ht.2⟩) hb)

omit [Fintype V] in
theorem vertical_nonneg (hb : 0 ≤ b) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi/2)) : 0 ≤ vertical b t :=
  smul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos, ht.2])) hb

theorem log_turn_anti (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AntitoneOn (fun t => Real.log (turnZ x y J a b t)) (Set.Icc 0 (Real.pi/2)) := by
  have h := log_turn_derivative x y J a b
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt) ?_
  intro t ht
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => mul_nonneg (ha i)
    (M_nonneg x y hJ _ (vertical_nonneg hb (interior_subset ht)) i))

theorem turnZ_cost (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi/2)) :
    Z x y J (a+b) 0 ≤ Real.exp (2 * Angle.cross x y J a b) * turnZ x y J a b t := by
  refine (Z_le x y hJ ha hb).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h := log_turn_anti x y hJ ha hb ht (Set.right_mem_Icc.mpr (by positivity)) ht.2
  simp only [turnZ_half] at h
  exact (Real.log_le_log_iff (Z_pos _ _ _ _ _) (turnZ_pos _ _ _ _ _ _)).mp h

theorem torque_difference (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi/2)) :
    torque x y J (a+d) b t - torque x y J a b t ≤
      Real.exp (2 * Angle.cross x y J (a+d) b) * transfer x y J (a+d) b d := by
  have he : horizontal (a+d) b t = horizontal a b t + d := by
    unfold horizontal
    abel
  rw [torque, torque, ← Finset.sum_sub_distrib, transfer, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := Y_anti x y hJ (horizontal_nonneg ha hb ht) (vertical_nonneg hb ht) hd i
  rw [← he] at hm
  have hu := M_upper x y hJ (add_nonneg ha hd) hb
    (turnZ_cost x y hJ (add_nonneg ha hd) hb ht) i
  rw [Pi.add_apply, add_mul, mul_left_comm _ (d i)]
  exact (sub_le_iff_le_add.mpr
    ((add_le_add (mul_le_mul_of_nonneg_left hm (ha i))
      (mul_le_mul_of_nonneg_left hu (hd i))).trans_eq (add_comm _ _)))

theorem mixed (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    Z x y J (a+d+b) 0 * Z x y J a 0 ≤
      Real.exp (Real.pi / 2 * (Real.exp (2 * Angle.cross x y J (a+d) b) *
        transfer x y J (a+d) b d)) * Z x y J (a+d) 0 * Z x y J (a+b) 0 := by
  let q := Real.exp (2 * Angle.cross x y J (a+d) b) * transfer x y J (a+d) b d
  let F (t : ℝ) :=
    Real.log (turnZ x y J (a+d) b t) - Real.log (turnZ x y J a b t) + t * q
  have hf (t) : HasDerivAt F
      (-torque x y J (a+d) b t - -torque x y J a b t + q) t := by
    have h := ((log_turn_derivative x y J (a+d) b t).sub
      (log_turn_derivative x y J a b t)).add ((hasDerivAt_id' t).mul_const q)
    rw [one_mul] at h
    exact h
  have hm : MonotoneOn F (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) ?_
    intro t ht
    have h : torque x y J (a+d) b t - torque x y J a b t ≤ q :=
      torque_difference x y hJ ha hb hd (interior_subset ht)
    linarith

  have hπ : 0 ≤ Real.pi / 2 := by positivity
  have h := hm (Set.left_mem_Icc.mpr hπ) (Set.right_mem_Icc.mpr hπ) hπ
  simp only [F, turnZ_zero, turnZ_half, zero_mul, add_zero] at h
  have hp := log_orthogonal x y hJ ha hb hd
  rw [← Real.log_le_log_iff (mul_pos (Z_pos _ _ _ _ _) (Z_pos _ _ _ _ _))
    (mul_pos (mul_pos (Real.exp_pos _) (Z_pos _ _ _ _ _)) (Z_pos _ _ _ _ _)),
    Real.log_mul (Z_pos _ _ _ _ _).ne' (Z_pos _ _ _ _ _).ne',
    Real.log_mul (mul_pos (Real.exp_pos _) (Z_pos _ _ _ _ _)).ne' (Z_pos _ _ _ _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Z_pos _ _ _ _ _).ne', Real.log_exp]
  unfold q at h
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
