module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Response
import Mathlib.Tactic.Positivity

/-! With vanishing forcing the measured coefficient tends to the
stationary neutral reading. This reading separates the pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion
open scoped Topology

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    {M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C} {F : E →L[ℝ] H} {R : H →L[ℝ] E}
    {n : ℕ} {W : ℤ → ℕ → E →L[ℝ] E}
    {γ : ℝ} {A : Source X E n →L[ℝ] Source X E n}

theorem pure_coeff (x : X) (n : ℕ) (i : ℤ) : coeff M F R n i (x,0) = R (M.anchor x) := by
  have hz (j : ℤ) : part M (interval n) j (drive X F n (x,0)) = 0 := by
    rw [part_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    change M.row j t.val (F 0) = 0
    rw [map_zero,map_zero]
  have he : input X E n i (x,0) = 0 := by
    by_cases hi : i ∈ interval n
    · exact input_mem _ hi
    rw [input,dite_eq_right hi,_root_.zero_apply]
  rw [coeff_apply,he,add_zero,state,ContinuousLinearMap.comp_apply,
    solve_apply,hz,hz,map_zero,sub_zero,zero_add]
  rfl

theorem separates (h : Right M) (ht : ‖remainder T F R‖ < 1) {x : X}
    (hx : x ≠ 0) : R (M.anchor x) ≠ 0 := by
  intro he
  have hu : remainder T F R (M.anchor x) = M.anchor x := by
    rw [remainder,_root_.sub_apply,ContinuousLinearMap.comp_apply,he,map_zero,sub_zero,← h.fixed]
    rfl
  have ha : M.anchor x ≠ 0 := fun haz => hx (by rw [← h.anchor x,haz,map_zero])
  exact (lt_irrefl _ ((ContinuousLinearMap.le_opNorm _ _).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr ha) ht) |>.trans_eq (congrArg norm hu).symm))

variable [CompleteSpace E] [CompleteSpace X]

theorem corrected_difference (hn : ‖1 - conjugate γ A‖ ≤ 1/2) (f : Source X E n) :
    ‖tilt X E (interval n) (-γ) (inverse A f - f)‖ ≤
      ‖1 - conjugate γ A‖ * (2 * ‖tilt X E (interval n) (-γ) f‖) := by
  have he := (1 - conjugate γ A).le_opNorm_of_le (inverse_bound hn f)
  rw [_root_.sub_apply,conjugate,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    tilt_reverse,inverse_eq hn] at he
  rw [map_sub]
  exact he

variable {σ : Type*} {l : Filter σ} {K : σ → ℕ} {c L : ℝ}
    {V : σ → ℤ → ℕ → E →L[ℝ] E}

omit [CompleteSpace E] [CompleteSpace X] in
theorem deviation_zero (M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C)
    (h : Moving l K V (kernel T F R) c L)
    (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) (hc : γ < c) :
    Tendsto (fun s => ‖1 - conjugate γ (adjust M F R (V s) (K s))‖) l (𝓝 0) := by
  have hp := coeffCost_pos (P := P) (F := F) (R := R) hγ hρ hC
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd := div_pos (half_pos hε) hp
  filter_upwards [delay_close h hγ.le hc hd] with s hs
  rw [dist_zero_right,norm_norm]
  exact (near hγ hρ hC hd.le hs).trans_lt
    ((div_mul_cancel₀ _ hp.ne').trans_lt (half_lt_self hε))

theorem response_limit (M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C)
    (h : Moving l K V (kernel T F R) c L)
    (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) (hc : γ < c) (x : X) (j : ℤ) :
    Tendsto (fun s => response M F R (V s) (K s) j (x,0)) l (𝓝 (R (M.anchor x))) := by
  have ht := deviation_zero M h hγ hρ hC hc
  have ht' := ((ht.mul_const (2 * ‖x‖)).const_mul
    (coeffCost γ ρ C P F R)).mul_const (discount γ j)
  rw [zero_mul,mul_zero,zero_mul] at ht'
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ ht')
  filter_upwards [eventually_near M h hγ hρ hC hc] with s hs
  let A := adjust M F R (V s) (K s)
  let f : Source X E (K s) := (x,0)
  have hf : ‖tilt X E (interval (K s)) (-γ) f‖ = ‖x‖ := by
    have he : tilt X E (interval (K s)) (-γ) f = f := by
      refine Prod.ext rfl (funext fun i => ?_)
      exact smul_zero (discount (-γ) i.val)
    rw [he,Prod.norm_def]
    exact max_eq_left (show ‖(0 : ↥(interval (K s)) → E)‖ ≤ ‖x‖ by simp)
  have hh := coeff_bound (M := M) (F := F) (R := R) hγ hρ hC
    (tilt X E (interval (K s)) (-γ) (inverse A f - f)) j
  rw [tilt_reverse,map_sub,show coeff M F R (K s) j f = _ from pure_coeff x _ _] at hh
  have hb := corrected_difference hs f
  rw [hf] at hb
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (coeffCost_pos hγ hρ hC).le) (discount_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
