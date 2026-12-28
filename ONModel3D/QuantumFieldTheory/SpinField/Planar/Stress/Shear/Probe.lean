module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Gram
import UniqueCFT.Conformal.LowOrderInversion

/-! Pair the chart image of a face-diagonal magnetic pair with a single
stress at the chart image of the center. The magnetic inversion weights
cancel the chart factors exactly at every positive width below one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry ScalarStressKernel Insertion.Radial
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ h : ℝ}

/-- The image of the center lies at time 1/2, with both tensor indices
reflected by the differential of the inversion chart. -/
def center : Point 2 := (1 / 2 : ℝ) • axisTime

theorem center_time : center 0 = 1 / 2 := by simp [center]

theorem center_reflected : Conservation.frame.mulVec center = -center := by
  rw [Conservation.frame_diagonal]
  funext i
  fin_cases i <;> simp [center, axisTime, axis, Matrix.mulVec_diagonal]

def probe : PositiveWord 2 (Fin 2) where
  length := 1
  label _ := transform Conservation.frame (.inr (polarization .shear))
  point _ := center
  distinct := Function.injective_of_subsingleton _
  positive _ := center_time.symm ▸ one_half_pos

theorem probe_label : transform Conservation.frame ∘ probe.label =
    ![.inr (polarization .shear)] := by
  funext i
  change Fin 1 at i
  fin_cases i
  exact Conservation.transform_twice (.inr (polarization .shear))

theorem probe_point : (fun i => Conservation.frame.mulVec (probe.point i)) = ![-center] := by
  funext i
  change Fin 1 at i
  fin_cases i
  exact center_reflected

theorem probe_pair (hh : 0 < h) (h1 : h < 1) (s : Bool) (i : Fin 2) :
    reflectedPairing G probe (packet hh h1 (s, i)).positive =
      G 3 ![.inr (polarization .shear), .inl i, .inl i]
        ![-center, chart (h • unitDiagonal s), chart (-(h • unitDiagonal s))] := by
  let a := packet hh h1 (s, i)
  change G (1 + 2) (Fin.append (transform Conservation.frame ∘ probe.label)
    (.inl ∘ a.label)) (Fin.append (fun i => Conservation.frame.mulVec (probe.point i))
      (chart ∘ a.point)) = _
  erw [probe_label, probe_point, packet_point hh h1 s i]
  congr 1
  · funext k
    fin_cases k <;> rfl
  · funext k
    fin_cases k <;> rfl

theorem packet_poleScale (hh : 0 < h) (h1 : h < 1) (s : Bool) (i : Fin 2) (Δ : ℝ) :
    (packet hh h1 (s, i)).poleScale Δ =
      radius (h • unitDiagonal s + axisTime) ^ (2 * Δ) *
      radius (-(h • unitDiagonal s) + axisTime) ^ (2 * Δ) := by
  rw [Word.poleScale, packet_point]
  change (∏ j : Fin 2, radius (![h • unitDiagonal s, -(h • unitDiagonal s)] j + axisTime)
    ^ (2 * Δ)) = _
  rw [Fin.prod_univ_two]
  rfl

private theorem radial_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (Δ : ℝ) :
    (2 * h / (a * b)) ^ (3 - 2 * Δ) / (a⁻¹ ^ 3 * b⁻¹ ^ 3) =
      a ^ (2 * Δ) * b ^ (2 * Δ) * (2 * h) ^ (3 - 2 * Δ) := by
  have hs (u : ℝ) (hu : 0 < u) : u ^ (3 - 2 * Δ) = u ^ 3 / u ^ (2 * Δ) := by
    rw [Real.rpow_sub hu]
    norm_num
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow ha.le hb.le,
    hs a ha, hs b hb]
  field_simp

theorem chart_power {v : Point 2} (hv : radius v = h) (hh : 0 < h) (h1 : h < 1) (Δ : ℝ) :
    radius (chart v - chart (-v)) ^ (3 - 2 * Δ) /
      (radius (-center - chart v) ^ 3 * radius (-center - chart (-v)) ^ 3) =
      radius (v + axisTime) ^ (2 * Δ) * radius (-v + axisTime) ^ (2 * Δ) *
        (2 * h) ^ (3 - 2 * Δ) := by
  have hp := shift_ne (x := v) (hv ▸ h1.ne)
  have hn := shift_ne (x := -v) (by rw [radius_neg, hv]; exact h1.ne)
  have hrad : radius (inversion (v + axisTime) - inversion (-v + axisTime)) =
      radius ((v + axisTime) - (-v + axisTime)) /
        (radius (v + axisTime) * radius (-v + axisTime)) := UniqueCFT.radius_sub_inversion hp hn
  have he (z : Point 2) : -center - chart z = -inversion (z + axisTime) := by
    rw [chart, center]
    abel
  rw [he, he, radius_neg, radius_neg, inv_radius hp, inv_radius hn, chart, chart,
    sub_sub_sub_cancel_right, hrad, add_sub_add_right_eq_sub, radius_antipodal, hv]
  exact radial_power (radius_pos hp) (radius_pos hn) hh Δ

theorem chart_polarization (hh : 0 < h) (s : Bool) :
    contraction (polarization .shear)
      (threePointPolarization (-center) (chart (h • unitDiagonal s))
        (chart (-(h • unitDiagonal s)))) = (direction s : ℝ) / 2 := by
  have he (z : Point 2) : inversion (chart z - -center) = z + axisTime := by
    rw [chart, center, sub_neg_eq_add, sub_add_cancel, inv_twice]
  have hd : (h • unitDiagonal s) - -(h • unitDiagonal s) = (2 * h) • unitDiagonal s := by
    rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  change contraction _ (angular _) = _
  rw [he, he, add_sub_add_right_eq_sub, hd, angular_smul (by positivity : 0 < 2 * h)]
  rw [angular, unit_radius, one_pow, inv_one, one_smul, contraction_trace_adjustment,
    polarization_trace, mul_zero, sub_zero]
  exact shear_contraction s

theorem probe_pairing (ht : HasStressThreePoint G Δ)
    (hh : 0 < h) (h1 : h < 1) (s : Bool) (i : Fin 2) :
    reflectedPairing G probe (packet hh h1 (s, i)).positive =
      -(3 * Δ) / (8 * Real.pi) *
        ((packet hh h1 (s, i)).poleScale Δ * (2 * h) ^ (3 - 2 * Δ)) *
          ((direction s : ℝ) / 2) := by
  have hv := radius_pair hh s
  have hp : -center ≠ chart (h • unitDiagonal s) := by
    intro he
    have ht' := chart_positive (hv.trans_lt h1)
    rw [← he, Pi.neg_apply, center_time] at ht'
    norm_num at ht'
  have hn : -center ≠ chart (-(h • unitDiagonal s)) := by
    intro he
    have ht' := chart_positive (x := -(h • unitDiagonal s)) (by rw [radius_neg, hv]; exact h1)
    rw [← he, Pi.neg_apply, center_time] at ht'
    norm_num at ht'
  have hne : h • unitDiagonal s ≠ -(h • unitDiagonal s) :=
    fun he => smul_ne_zero hh.ne' (unit_ne_zero s) (neg_eq_self.mp he.symm)
  rw [probe_pair hh h1, ht i i _ _ _ hp hn (chart_injective.ne hne), ite_eq_left rfl]
  change _ * _ * contraction (polarization .shear) (threePointPolarization _ _ _) = _
  rw [chart_power hv hh h1, chart_polarization hh, packet_poleScale]

theorem probe_term (ht : HasStressThreePoint G Δ)
    (hh : 0 < h) (h1 : h < 1) (i : Bool × Fin 2) :
    packetWeight Δ h i / (packet hh h1 i).poleScale Δ *
      reflectedPairing G probe (packet hh h1 i).positive =
      (-(3 * Δ) / (8 * Real.pi)) / 4 := by
  obtain ⟨s, i⟩ := i
  have hn := ((packet hh h1 (s, i)).poleScale_pos Δ).ne'
  have hd : (direction s : ℝ) ^ 2 = 1 := by cases s <;> norm_num [direction]
  have hp : (2 * h) ^ (2 * Δ - 3) * (2 * h) ^ (3 - 2 * Δ) = 1 := by
    rw [← Real.rpow_add (by positivity), show 2 * Δ - 3 + (3 - 2 * Δ) = 0 by ring,
      Real.rpow_zero]
  rw [packetWeight, probe_pairing ht hh h1]
  dsimp only
  calc
    _ = (-(3 * Δ) / (8 * Real.pi)) / 4 * (direction s : ℝ) ^ 2 *
        ((2 * h) ^ (2 * Δ - 3) * (2 * h) ^ (3 - 2 * Δ)) := by
      field_simp
      ring
    _ = _ := by rw [hp, hd, mul_one, mul_one]

/-- The reflected mixed measurement is independent of the width. -/
theorem probe_response (ht : HasStressThreePoint G Δ) (hh : 0 < h) (h1 : h < 1) :
    (∑ i : Bool × Fin 2, packetWeight Δ h i / (packet hh h1 i).poleScale Δ *
      reflectedPairing G probe (packet hh h1 i).positive) = -(3 * Δ) / (8 * Real.pi) := by
  simp only [probe_term ht hh h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
