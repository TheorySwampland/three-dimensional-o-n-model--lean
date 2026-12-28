module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Wall

/-! # Uniform response bound from an axial displacement estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open Angle

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s R q Q : ℕ} {y : Site}

private theorem coarse_scale (hs : 1 ≤ s) (hQ : 4 ≤ Q) (hR : 64*Q*s ≤ R) :
    let q := R / (64*s)
    let r := R/200+1
    Q ≤ q ∧ 64*s*q ≤ R ∧ R ≤ 128*s*q ∧ 12*(s+r) ≤ R := by
  intro q r
  have he : 0 < 64*s := by omega
  have hq : Q ≤ q := (Nat.le_div_iff_mul_le he).mpr (by
    rw [← Nat.mul_assoc,Nat.mul_comm Q]
    exact hR)
  have hu : 64*s*q ≤ R := Nat.mul_div_le _ _
  have hl : 64*s ≤ 64*s*q := Nat.le_mul_of_pos_right _ (by omega)
  have hl' : 64*s ≤ R := hl.trans hu
  have hd : R < 64*s + 64*s*q := by
    have hm := Nat.mod_lt R he
    have ha := Nat.mod_add_div R (64*s)
    unfold q
    omega
  refine ⟨hq,hu,?_,?_⟩
  · rw [show 128*s = 64*s + 64*s by omega,Nat.add_mul]
    omega
  · unfold r
    omega

private theorem patch_subset {A : Finset Site} (hy : ∀ x ∈ A, ‖x-y‖ ≤ (R:ℝ)/200) :
    A ⊆ move y (box (R/200+1)) := by
  intro x hx
  rw [mem_move_iff,Critical.mem_box_norm]
  refine (hy x hx).trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 200)).mpr ?_)
  exact_mod_cast (show R ≤ (R/200 + 1) * 200 by omega)

private theorem compare_error {η K B x s q R : ℝ}
    (hη : 0 < η) (hK : 0 < K) (hB : 0 < B) (hs : 0 < s) (hq : 0 < q) (hR : 0 < R)
    (hR' : R ≤ 128*s*q)
    (hx : x^2 ≤ η^2 / (128*K^2*B^2) / q * B^2) :
    K*x ≤ η * Real.sqrt (s/R) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ K^2 * (η^2 / (128*K^2*B^2) / q * B^2) := by gcongr
    _ = η^2 * (1/(128*q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) hR).mpr
      (by nlinarith only [hR'])) (sq_nonneg _)

/-- A single axial little-o controls the response to every far wall patch.
The coarse scale q and the wall neighborhood are both integral. -/
theorem SmallAxis.smallPatch (ha : SmallAxis ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : SmallPatch := by
  obtain ⟨K,hK,hcross⟩ := uniformCross_covariance_of_twist hν ht
  obtain ⟨B,hB,hb⟩ := pin_bound hν ht
  intro η hη
  obtain ⟨Q,hQ,hlim⟩ := ha (η^2 / (128*K^2*B^2)) (by positivity)
  refine ⟨64*Q, by omega, ?_⟩
  intro s R hs hR A y _ hy hA t ht'
  let r := R/200+1
  let q := R/(64*s)
  have hscale : Q ≤ q ∧ 64*s*q ≤ R ∧ R ≤ 128*s*q ∧ 12*(s+r) ≤ R :=
    coarse_scale hs hQ hR
  obtain ⟨hq,he,hu,hgap⟩ := hscale
  have hr : 1 ≤ r := Nat.le_add_left _ _
  have hi : block s 0 ⊆ move (center s 0) (box s) := le_rfl
  have hj : A ⊆ move y (box r) := patch_subset hA
  have hdist : 12*((s:ℝ)+r) ≤ dist (center s 0) y := by
    rw [center_zero,dist_zero_left,wall_norm hy]
    exact_mod_cast hgap

  rw [← block_zero s]
  refine (hcross hs hr hi hj hdist (box R) t ht').trans ?_
  have hm := pin_mirror hν ht hs (by omega : 1 ≤ q) he (by omega : 10*r ≤ R) hy
    (pin_local ν r y A 1)
  have hh := hm.trans (mul_le_mul (hlim s q hs hq) (pin_variance_le hb hr hj 1)
    (variance_nonneg _ _) (by positivity))
  exact compare_error hη hK hB (Nat.cast_pos.mpr hs)
    (Nat.cast_pos.mpr (by omega : 0 < q)) (Nat.cast_pos.mpr (by omega : 0 < R))
    (by exact_mod_cast hu) hh

theorem SmallAxis.smallCross (ha : SmallAxis ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : SmallCross :=
  (ha.smallPatch hν ht).smallCross

theorem ZeroMass.smallCross (hm : ZeroMass ν (H ν))
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : SmallCross :=
  (hm.smallAxis hν ht).smallCross hν ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
