module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Interior

/-! The meeting term uses the local fourth-moment scale at short
distances. The double-charge transverse row controls the near crossing
term and, together with the mixed row, both far terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Charge.Tail (radius rowConstant rowConstant_pos)
open StatisticalMechanics.PhaseDiagram.Decay (axis)

variable {ν : State} {δ A b D h : ℝ}

/-- Local meeting term and crossing term, with the diagonal paid separately. -/
def interior (ν : State) (s : ℕ) (h : ℝ) : ℝ :=
  (s:ℝ)^3 * amplitude ν s ^ 4 + harmonic h ^ 2 * (1 + ∑ x ∈ box s, sine h x)

/-- Sum of the local and exterior costs per unit volume. -/
def meeting (ν : State) (s : ℕ) (h : ℝ) : ℝ :=
  interior ν s h + ∑' x, exterior s h x

theorem interior_bound (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hb : 0 < b) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      (∀ i : ℕ, 2^i ≤ 2^j → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i)) →
      interior ν (2^j) h ≤ C * (↑((2:ℕ)^j):ℝ)^3 * harmonic h ^ 4 := by
  obtain ⟨c,hc,hl⟩ := harmonic_lower hν hδ hA hy hb
  obtain ⟨K,hK,hv⟩ := harmonic_volume hν hδ hA hy hb
  have hR := rowConstant_pos hδ hA
  have hd := zero_lt_one.trans_le hD
  let E := 1 + 1000 * D * rowConstant δ A
  have he : 0 < E := by unfold E; positivity
  refine ⟨1/c^4 + E*K,by positivity,fun j h hh hm hk => ?_⟩
  have h₁ : amplitude ν (2^j) ^ 4 ≤ 1 / c^4 * harmonic h ^ 4 := by
    have ht := pow_le_pow_left₀ (mul_pos hc (amplitude_pos hν _)).le (hl j h hh hm) 4
    rw [mul_pow] at ht
    rwa [one_div,le_inv_mul_iff₀ (by positivity)]
  have h₂ := (sine_box hν hδ hA (hy j) hh hD hk).trans
    (mul_le_mul_of_nonneg_left (hv j h hh hm) he.le)
  unfold interior
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans_eq (by unfold E; ring)

/-- The pointwise exterior estimate needs only the neutral charge at
the one box radius, and no transverse mass comparison. -/
theorem profile_bound (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hb : 0 < b) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      Charge.axial (state h) (2^j) ≤ D * Charge.axial ν (2^j) →
      ∀ x ∉ box (2^j), profile h x ≤ C * harmonic h ^ 2 * ↑((2:ℕ)^j) / (1 + radius x : ℝ) := by
  obtain ⟨c,hc,hl⟩ := harmonic_lower hν hδ hA hy hb
  obtain ⟨F,hF,hf⟩ := exterior_profile
  let E := max (D/c^2) (Critical.pointDecayConstant/b^2)
  have hd := zero_lt_one.trans_le hD
  have he : 0 < E := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨F*E,by positivity,fun j h hh hm hk =>
    hf h hh (2^j) (one_le_pow₀ one_le_two) E he ?_ ?_⟩
  · have ht := pow_le_pow_left₀ (mul_pos hc (amplitude_pos hν _)).le (hl j h hh hm) 2
    rw [mul_pow,amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _)] at ht
    have hz := (sine_neutral hh (axis (2^j))).trans hk
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith only [hz,(sine_bounds hh (axis (2^j))).1]
  · exact (ordinary_axis hν hh (one_le_pow₀ one_le_two) hb hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))

theorem meeting_bound (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hb : 0 < b) (hD : 1 ≤ D)
    (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      (∀ i : ℕ, 2^i ≤ 2^j → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i)) →
      work (2^j) h ≤ 1 →
      h * magnet h * ∑' x, sine h x ≤ R * harmonic h ^ 2 →
      Summable (exterior (2^j) h) ∧
      h * magnet h * meeting ν (2^j) h ≤ C * Real.sqrt (work (2^j) h) * harmonic h ^ 4 := by
  obtain ⟨K,hK,hi⟩ := interior_bound hν hδ hA hy hb hD
  obtain ⟨F,hF,hf⟩ := profile_bound hν hδ hA hy hb hD
  let G := max F R
  have hg : 0 < G := hF.trans_le (le_max_left ..)
  refine ⟨K + 53*G^2,by positivity,fun j h hh hm hk hw hr => ?_⟩
  have hs : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hm' := magnet_pos hh
  obtain ⟨ht,ht'⟩ := exterior_cost hh hs hw hg
    (fun x hx => (hf j h hh hm (hk _ le_rfl) x hx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)) (by positivity))
        (by positivity))) (hr.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))
  have hq : work (2^j) h ≤ Real.sqrt (work (2^j) h) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (work_pos hs hh).le,sq]
    exact mul_le_of_le_one_right (work_pos hs hh).le hw
  refine ⟨ht,?_⟩
  rw [meeting,mul_add,add_mul,add_mul]
  refine add_le_add ?_ ht'
  refine (mul_le_mul_of_nonneg_left (hi j h hh hm hk) (mul_pos hh hm').le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hK.le)
    (by positivity))
  unfold work
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
