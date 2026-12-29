module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Compression

/-! Uniformly bounded operators converge on every physical vector
when their squared compressions commute with a cyclic algebra. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter Metric ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Strong convergence on the vacuum extends in the ambient norm to every physical vector. -/
theorem tendsto_of_cyclic {ι : Type*} {l : Filter ι} {V : H →ₗᵢ[ℂ] E} {Ω : H}
    {A : VonNeumannAlgebra H} {Z : ι → E →L[ℂ] E} {C : ℝ}
    (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (hC : ∀ i, ‖Z i‖ ≤ C)
    (hcomm : ∀ i, pullback V (star (Z i) * Z i) ∈ A.commutant)
    (hΩ : Tendsto (fun i => Z i (V Ω)) l (𝓝 0)) :
    ∀ x : H, Tendsto (fun i => Z i (V x)) l (𝓝 0) := by
  let T (i : ι) := pullback V (star (Z i) * Z i)
  have hstar : Tendsto (fun i => star (Z i) (Z i (V Ω))) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun i => C * ‖Z i (V Ω)‖) (fun _ => norm_nonneg _) (fun i => ?_) ?_
    · exact ((star (Z i)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_star (Z i)).trans_le (hC i)) (norm_nonneg _))
    simpa only [norm_zero,mul_zero] using hΩ.norm.const_mul C
  have hT : Tendsto (fun i => T i Ω) l (𝓝 0) := by
    have hs := (V.toContinuousLinearMap.adjoint.continuous.tendsto 0).comp hstar
    rw [map_zero] at hs
    exact hs
  have horbit (S : H →L[ℂ] H) (hS : S ∈ A) :
      Tendsto (fun i => ‖Z i (V (S Ω))‖) l (𝓝 0) := by
    have hTS : Tendsto (fun i => T i (S Ω)) l (𝓝 0) := by
      have hs := (S.continuous.tendsto 0).comp hT
      rw [map_zero] at hs
      refine hs.congr (fun i => ?_)
      exact congrArg (fun T : H →L[ℂ] H => T Ω) ((VonNeumannAlgebra.mem_commutant_iff.mp
        (hcomm i)) S hS)
    have hi : Tendsto (fun i => ⟪S Ω,T i (S Ω)⟫_ℂ) l (𝓝 0) := by
      simpa only [inner_zero_right] using (tendsto_const_nhds (x := S Ω)).inner (𝕜 := ℂ) hTS
    have he (i : ι) : ‖Z i (V (S Ω))‖ ^ 2 = (⟪S Ω,T i (S Ω)⟫_ℂ).re := by
      calc
        _ = (⟪V (S Ω),(star (Z i) * Z i) (V (S Ω))⟫_ℂ).re :=
          (Z i).apply_norm_sq_eq_inner_adjoint_right _
        _ = _ := congrArg Complex.re (pullback_inner V (star (Z i) * Z i) (S Ω) (S Ω)).symm
    have hsq : Tendsto (fun i => ‖Z i (V (S Ω))‖ ^ 2) l (𝓝 0) := by
      simp_rw [he]
      have hr := (Complex.continuous_re.tendsto 0).comp hi
      rw [Complex.zero_re] at hr
      exact hr
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let L := max C 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨_,⟨S,hS,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (hcyc x) _ (div_pos (half_pos hε) hL)
  have hx' : L * ‖x - S Ω‖ < ε/2 := by
    rw [dist_eq_norm] at hx
    simpa only [mul_comm] using (lt_div_iff₀ hL).mp hx
  filter_upwards [(horbit S hS).eventually_lt_const (half_pos hε)] with i hi
  have hd : ‖Z i (V x) - Z i (V (S Ω))‖ ≤ L * ‖x - S Ω‖ := by
    rw [← map_sub,← map_sub]
    refine ((Z i).le_opNorm _).trans ?_
    rw [V.norm_map]
    exact mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left _ _)) (norm_nonneg _)
  refine (dist_triangle _ (Z i (V (S Ω))) _).trans_lt ?_
  simp only [dist_eq_norm,sub_zero]
  exact (add_lt_add (hd.trans_lt hx') hi).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
