module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Recentre

/-! The moments of the marks with one end at the origin and the other end `b` far away, for
points at different scales: the second moment is the two-point function of the residues and in
the third moment only the order of the scales survives, endpoint.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {b u v w x y z : Space} {ε δ : ℝ} {L : ℕ}

theorem far_ratio (hδ : δ ≤ 1 / 2) (hb : 0 < ‖b‖) (h : ‖x‖ ≤ δ * ‖b‖) :
    |‖b‖ * ‖b - x‖⁻¹ - 1| ≤ 2 * δ := by
  have h1 := abs_le.mp (abs_norm_sub_norm_le b (b - x))
  rw [sub_sub_cancel] at h1
  have h2 : ‖b‖ / 2 ≤ ‖b - x‖ := by nlinarith
  have h3 : 0 < ‖b - x‖ := by linarith
  have h4 : ‖b‖ * ‖b - x‖⁻¹ - 1 = (‖b‖ - ‖b - x‖) * ‖b - x‖⁻¹ := by field_simp
  rw [h4,abs_mul,abs_of_pos (inv_pos.mpr h3),← div_eq_mul_inv,div_le_iff₀ h3]
  have h5 : |‖b‖ - ‖b - x‖| ≤ ‖x‖ := abs_le.mpr h1
  have h6 := norm_nonneg x
  have h7 : 0 ≤ δ := by
    by_contra! h8
    nlinarith
  nlinarith

/-- The weights of the two ends in the second moment. -/
theorem swing_weight (hδ : δ ≤ 1 / 8) (hb : 0 < ‖b‖) (hx : ‖x‖ ≤ δ * ‖b‖) (hy : ‖y‖ ≤ δ * ‖b‖)
    (hxy : ‖x‖ ≤ δ * ‖y‖ ∨ ‖y‖ ≤ δ * ‖x‖) (hd : 0 < ‖x - y‖) :
    1 - 8 * δ ≤ |‖x‖ * (‖b‖ * ‖b - x‖⁻¹) - ‖y‖ * (‖b‖ * ‖b - y‖⁻¹)| / ‖x - y‖ := by
  have h1 := abs_le.mp (far_ratio (by linarith) hb hx)
  have h2 := abs_le.mp (far_ratio (by linarith) hb hy)
  have h3 := norm_sub_le x y
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  set s := ‖b‖ * ‖b - x‖⁻¹
  set t := ‖b‖ * ‖b - y‖⁻¹
  have hδ0 : 0 ≤ δ := by
    by_contra! h8
    nlinarith
  rw [le_div_iff₀ hd]
  rcases hxy with h | h
  · refine le_trans ?_ (neg_le_abs _)
    have h4 : ‖x‖ * s ≤ ‖x‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) hx0
    have h5 : ‖y‖ * (1 - 2 * δ) ≤ ‖y‖ * t := mul_le_mul_of_nonneg_left (by linarith) hy0
    have h6 : (1 - 8 * δ) * ‖x - y‖ ≤ (1 - 8 * δ) * (‖y‖ + δ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_nonneg hδ0 hy0,mul_nonneg (mul_nonneg hδ0 hδ0) hy0]
  · refine le_trans ?_ (le_abs_self _)
    have h4 : ‖y‖ * t ≤ ‖y‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) hy0
    have h5 : ‖x‖ * (1 - 2 * δ) ≤ ‖x‖ * s := mul_le_mul_of_nonneg_left (by linarith) hx0
    have h6 : (1 - 8 * δ) * ‖x - y‖ ≤ (1 - 8 * δ) * (‖x‖ + δ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_nonneg hδ0 hx0,mul_nonneg (mul_nonneg hδ0 hδ0) hx0]

/-- The second moment. -/
theorem swing_point (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b x y : Space) (ε δ : ℝ) (L : ℕ), 0 < ε → δ ≤ 1 / 8 → 0 < ‖b‖ →
      ‖x‖ ≤ δ * ‖b‖ → ‖y‖ ≤ δ * ‖b‖ → (‖x‖ ≤ δ * ‖y‖ ∨ ‖y‖ ≤ δ * ‖x‖) → Posed L ε [0,b,x,y] →
        ∀ η : ℝ, 0 < η → ∀ᶠ R in atTop, coefficient i j ν R ^ 2 * |sway i j ν L ε R x y| - C * δ - η ≤
          ‖x‖ * ‖y‖ * ‖b‖ * (|swing i j ν R 0 b x y| / 4) := by
  obtain ⟨C,hC,h1⟩ := posed_link h hij hf
  obtain ⟨A,B,hA,hp⟩ := hf.positive h hij
  refine ⟨8 * B ^ 2 * C + 1,by positivity,fun b x y ε δ L hε hδ hb hx hy hxy hF η hη => ?_⟩
  have h2 := h1 x y ε L hε (hF.sublist (by simp))
  have h3 := (posed_swing h hij hf hε hF).const_mul (‖x‖ * ‖y‖ * ‖b‖)
  rw [mul_zero] at h3
  simp only [Posed,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    List.pairwise_cons,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true] at hF
  obtain ⟨-,⟨-,⟨-,x0⟩,-,y0⟩,-,-,d0⟩ := hF
  rw [zero_sub,norm_neg] at x0 y0
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hd : 0 < ‖x - y‖ := by linarith
  have hw := swing_weight hδ hb hx hy hxy hd
  have hδ0 : 0 ≤ δ := by
    by_contra! h8
    nlinarith
  filter_upwards [h2,hp,h3.abs.eventually_le_const (by rw [abs_zero]; exact mul_pos four_pos hη)]
    with R h4 h5 h6
  set α := coefficient i j ν R
  have hα : 0 < α := hA.trans_le h5.1
  set l := link i j ν L ε R x y
  set c := ‖(0:Space) - y‖⁻¹ * ‖b - x‖⁻¹ - ‖(0:Space) - x‖⁻¹ * ‖b - y‖⁻¹ with hc
  have e1 : ‖x‖ * ‖y‖ * ‖b‖ * (c * l) = (‖x‖ * (‖b‖ * ‖b - x‖⁻¹) - ‖y‖ * (‖b‖ * ‖b - y‖⁻¹)) * l := by
    rw [hc,zero_sub,zero_sub,norm_neg,norm_neg]
    field_simp
  have e2 : |l| = 4 * α ^ 2 * |sway i j ν L ε R x y| / ‖x - y‖ := by
    rw [sway,abs_div,abs_mul,abs_norm,abs_of_pos (by positivity : 0 < 4 * α ^ 2)]
    field_simp
    rfl
  have h7 : 4 * α ^ 2 * |sway i j ν L ε R x y| * (1 - 8 * δ) ≤ |‖x‖ * ‖y‖ * ‖b‖ * (c * l)| := by
    rw [e1,abs_mul,e2]
    calc _ ≤ 4 * α ^ 2 * |sway i j ν L ε R x y| *
          (|‖x‖ * (‖b‖ * ‖b - x‖⁻¹) - ‖y‖ * (‖b‖ * ‖b - y‖⁻¹)| / ‖x - y‖) := by gcongr
      _ = _ := by ring
  have h8 := abs_sub_abs_le_abs_sub (‖x‖ * ‖y‖ * ‖b‖ * (c * l)) (‖x‖ * ‖y‖ * ‖b‖ * swing i j ν R 0 b x y)
  rw [← mul_sub,abs_mul _ (c * l - _),abs_sub_comm (c * l),← abs_mul] at h8
  have h9 : |‖x‖ * ‖y‖ * ‖b‖ * swing i j ν R 0 b x y| = ‖x‖ * ‖y‖ * ‖b‖ * |swing i j ν R 0 b x y| := by
    rw [abs_mul,abs_of_pos (by positivity)]
  rw [h9] at h8
  have h10 : α ^ 2 * |sway i j ν L ε R x y| * δ ≤ B ^ 2 * C * δ := by
    gcongr
    exact h5.2
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
