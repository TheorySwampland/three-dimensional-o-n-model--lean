module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension

/-! Keep the entire finite range of covariance steps and field
magnifications on one realization before selecting its wall record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open Mode (power)

variable {P Q : FieldLaw 2} {H A : Dipole} {m : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
  {η Δ e α a D W p b : ℝ} {U : Set (FieldLaw 2)}

theorem sample (ho : Reheat.Orbit P G η) (hQ : Q ∈ cluster P G) (hΔ : Scales Q Δ)
    (h : Radial Q H A Δ e α a 1 D) (hα : 0 < α) (ha : 0 < a)
    (hp : e < p) (hb : e < b) (hW : 0 < W) (hw : WallBound m W)
    (hc : ∀ r, 1 ≤ r → ∀ s, r ≤ s → covariance P G H A r s ≤ W * m r s)
    (hU : U ∈ 𝓝 Q) (n : ℕ) :
    ∃ (r : ℝ) (k : ℕ) (z : ℝ), 1 ≤ r ∧ n ≤ k ∧ Selected m p r k z ∧
      zoom P G (2^k * r) ∈ U ∧
      (2:ℝ)^(-b) * covariance P G H A r (2^k * r) < covariance P G H A r (2 * (2^k * r)) := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp (strict_step h hα ha hb)
  obtain ⟨B,hB,hmax⟩ := threshold W p (max n l)
  obtain ⟨N,hN⟩ := ((growth h hα ha hp).eventually_gt_atTop (W * B)).exists
  obtain ⟨s,hs,hf⟩ := ho.realize hQ
  let T := Real.exp ∘ s
  have ht : Tendsto T atTop atTop := Real.tendsto_exp_atTop.comp hs
  have hq : HasFieldLimit atTop (zoom P G ∘ T) Q := hf
  have hm (j : ℕ) :
      Tendsto (fun i => covariance P G H A (T i) (2^j * T i)) atTop (𝓝 (reading Q H A Δ j)) := by
    simpa only [reading, Mode.radius, pow_zero, inv_one, one_mul] using
      Mode.covariance_limit ho ht hq hΔ H A 0 j
  have hu (j : ℕ) : Tendsto (fun i => zoom P G (2^j * T i)) atTop (𝓝 Q) := by
    have hj : 0 < (2:ℝ)^j := by positivity
    apply zoom_limit_fixed ho.strict.positive ht hq.1 hΔ hj
    rw [← ho.power hQ hΔ _ hj]
    exact ho.ratio_at_limit ht hq.1 hj
  have hv : ∀ᶠ i in atTop, ∀ j ∈ Set.Ico l N, zoom P G (2^j * T i) ∈ U ∧
      (2:ℝ)^(-b) * covariance P G H A (T i) (2^j * T i) <
        covariance P G H A (T i) (2^(j+1) * T i) :=
    (eventually_all_finite (Set.finite_Ico l N)).mpr fun j hj =>
      ((hu j).eventually hU).and (((hm j).const_mul _).eventually_lt (hm (j+1)) (hl j hj.1))
  obtain ⟨i,hi,hu',hi'⟩ := ((ht.eventually_ge_atTop 1).and
    (hv.and (((hm N).const_mul _).eventually_const_lt hN))).exists
  obtain ⟨k,hk,hk',z,hz⟩ := select hW hw hc hB hmax hi hi'
  obtain ⟨hn,hl'⟩ := max_le_iff.mp hk
  obtain ⟨hv',hc'⟩ := hu' k ⟨hl',hk'⟩
  rw [pow_succ', mul_assoc] at hc'
  exact ⟨T i,k,z,hi,hn,hz,hv',hc'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
