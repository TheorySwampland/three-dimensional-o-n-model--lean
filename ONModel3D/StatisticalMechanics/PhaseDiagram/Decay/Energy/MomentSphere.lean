module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.MeanForm
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Rotate

/-! Radial moments of the quartic and sextic invariants for the spherical mean
in summable/laplacian.md. Permutations and a rotation by 45 degrees in one
coordinate plane suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation

/-- Rotation by 45 degrees in the plane of the first two coordinates. -/
def eighth : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(√2)⁻¹,-(√2)⁻¹,0;(√2)⁻¹,(√2)⁻¹,0;0,0,1]

theorem half_sq : (√2)⁻¹ * (√2)⁻¹ = (1/2:ℝ) := by
  rw [← mul_inv,Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem preserving_eighth :
    MeasurePreserving (fun x : Point 2 => eighth.mulVec x) volume volume := by
  apply QuantumFieldTheory.SpinField.OrderedPhase.Spectral.preserving_rotation
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eighth,Matrix.mul_apply,Fin.sum_univ_three,half_sq] <;> norm_num
  · simp [eighth,Matrix.det_fin_three,half_sq]
    norm_num

theorem eighth_apply (x : Point 2) :
    eighth.mulVec x = ![(√2)⁻¹*(x 0 - x 1),(√2)⁻¹*(x 0 + x 1),x 2] := by
  ext i
  fin_cases i <;> simp [eighth,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

variable {g : ℝ → ℝ}

theorem integral_eighth {F : Point 2 → ℝ} (hF : Continuous F) :
    ∫ x : Point 2, F ![(√2)⁻¹*(x 0 - x 1),(√2)⁻¹*(x 0 + x 1),x 2] = ∫ x, F x := by
  have h := integral_map (μ := (volume : Measure (Point 2)))
    preserving_eighth.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [preserving_eighth.map_eq] at h
  simp only [h,eighth_apply]

theorem integral_perm (e : Equiv.Perm (Fin 3)) (F : Point 2 → ℝ) :
    ∫ x : Point 2, F (x ∘ e) = ∫ x, F x := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) e.symm).integral_comp'
    (g := F)
  have he (x : Point 2) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) e.symm x = x ∘ e := by
    ext i
    obtain ⟨a,rfl⟩ := e.symm.surjective i
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    simp
  simpa only [he] using h

/-- A radial weight times a polynomial of the coordinates. -/
def radial (g : ℝ → ℝ) (i j k : ℕ) : ℝ :=
  ∫ x : Point 2, x 0^i * x 1^j * x 2^k * g (∑ i, x i^2)

theorem radial_integrable (hg : Continuous g) (hs : HasCompactSupport g) (i j k : ℕ) :
    Integrable fun x : Point 2 => x 0^i * x 1^j * x 2^k * g (∑ i, x i^2) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (|R|+1)) fun x hx => ?_
  have hx' : g (∑ i, x i^2) ≠ 0 := fun h0 => hx (by simp [h0])
  have hb := hR (subset_tsupport g hx')
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at hb
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : x i^2 ≤ ∑ i, x i^2 :=
    Finset.single_le_sum (f := fun i => x i^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith [(le_abs_self _).trans hb,le_abs_self R,abs_nonneg R]

theorem square_three (x : Point 2) : ∑ i, x i^2 = x 0^2 + x 1^2 + x 2^2 :=
  Fin.sum_univ_three _

theorem radial_swap (i j k : ℕ) : radial g i j k = radial g j i k := by
  rw [radial,← integral_perm (Equiv.swap 0 1)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h0 : (x ∘ Equiv.swap 0 1) 0 = x 1 := rfl
  have h1 : (x ∘ Equiv.swap 0 1) 1 = x 0 := rfl
  have h2 : (x ∘ Equiv.swap 0 1) 2 = x 2 := rfl
  simp only [square_three,h0,h1,h2]
  rw [add_comm (x 1^2),mul_comm (x 1^i)]

theorem radial_cycle (i j k : ℕ) : radial g i j k = radial g k i j := by
  rw [radial,← integral_perm (Equiv.addRight 1)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h0 : (x ∘ Equiv.addRight 1) 0 = x 1 := rfl
  have h1 : (x ∘ Equiv.addRight 1) 1 = x 2 := rfl
  have h2 : (x ∘ Equiv.addRight 1) 2 = x 0 := rfl
  simp only [square_three,h0,h1,h2]
  rw [show x 1^2 + x 2^2 + x 0^2 = x 0^2 + x 1^2 + x 2^2 by ring]
  ring

theorem radial_turn (hg : Continuous g) (hs : HasCompactSupport g) (k : ℕ) :
    6 * radial g 2 2 k = radial g 4 0 k + radial g 0 4 k := by
  have hi := radial_integrable hg hs
  have h : radial g 2 2 k = ∫ x : Point 2, (1/4 * (x 0^4 * x 1^0 * x 2^k * g (∑ i, x i^2)) +
      1/4 * (x 0^0 * x 1^4 * x 2^k * g (∑ i, x i^2)) -
      1/2 * (x 0^2 * x 1^2 * x 2^k * g (∑ i, x i^2))) := by
    refine (integral_eighth (F := fun x => x 0^2 * x 1^2 * x 2^k * g (∑ i, x i^2))
      (by fun_prop)).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    have hq : ((√2)⁻¹:ℝ)^2 = 1/2 := by rw [pow_two,half_sq]
    simp only [square_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      mul_pow,hq,pow_zero]
    rw [show 1/2*(x 0 - x 1)^2 + 1/2*(x 0 + x 1)^2 + x 2^2 = x 0^2 + x 1^2 + x 2^2 by ring]
    ring
  rw [integral_sub (((hi _ _ _).const_mul _).fun_add ((hi _ _ _).const_mul _))
    ((hi _ _ _).const_mul _),integral_add ((hi _ _ _).const_mul _) ((hi _ _ _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  change _ = 1/4 * radial g 4 0 k + 1/4 * radial g 0 4 k - 1/2 * radial g 2 2 k at h
  linarith

theorem radial_turn_six (hg : Continuous g) (hs : HasCompactSupport g) :
    5 * (radial g 4 2 0 + radial g 2 4 0) = radial g 6 0 0 + radial g 0 6 0 := by
  have hi := radial_integrable hg hs
  have h : radial g 4 2 0 + radial g 2 4 0 =
      ∫ x : Point 2, (1/4 * (x 0^6 * x 1^0 * x 2^0 * g (∑ i, x i^2)) +
        1/4 * (x 0^0 * x 1^6 * x 2^0 * g (∑ i, x i^2)) -
        1/4 * (x 0^4 * x 1^2 * x 2^0 * g (∑ i, x i^2) +
          x 0^2 * x 1^4 * x 2^0 * g (∑ i, x i^2))) := by
    unfold radial
    rw [← integral_add (hi _ _ _) (hi _ _ _)]
    refine (integral_eighth (F := fun x => x 0^4 * x 1^2 * x 2^0 * g (∑ i, x i^2) +
      x 0^2 * x 1^4 * x 2^0 * g (∑ i, x i^2)) (by fun_prop)).symm.trans
      (integral_congr_ae (.of_forall fun x => ?_))
    have hq : ((√2)⁻¹:ℝ)^2 = 1/2 := by rw [pow_two,half_sq]
    have hq' : ((√2)⁻¹:ℝ)^4 = 1/4 := by
      rw [show 4 = 2*2 by rfl,pow_mul,hq]
      norm_num
    simp only [square_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      mul_pow,hq,hq',pow_zero]
    rw [show 1/2*(x 0 - x 1)^2 + 1/2*(x 0 + x 1)^2 + x 2^2 = x 0^2 + x 1^2 + x 2^2 by ring]
    ring
  rw [integral_sub (((hi _ _ _).const_mul _).fun_add ((hi _ _ _).const_mul _))
    (((hi _ _ _).fun_add (hi _ _ _)).const_mul _),
    integral_add ((hi _ _ _).const_mul _) ((hi _ _ _).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add (hi _ _ _) (hi _ _ _)] at h
  change _ = 1/4 * radial g 6 0 0 + 1/4 * radial g 0 6 0 -
    1/4 * (radial g 4 2 0 + radial g 2 4 0) at h
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
