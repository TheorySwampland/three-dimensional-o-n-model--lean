module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Moment

/-! Combine the mark comparison, the cubic estimate and reflection in
the same window. The prescribed ratio in Good keeps the constants uniform
even when the two radii have a large separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open Filter MeasureTheory NonGaussian

private theorem absorb {c δ I T F s D m : ℝ} (hc : 0 < c) (hI : 0 < I) (hT : 0 < T)
    {Y : Finset Site} (hY : δ * s ≤ Y.card) {P Q H : Site → ℝ}
    (h₁ : ∀ y ∈ Y, c * (I*T) ≤ P y + D * I * H y)
    (h₂ : ∀ y ∈ Y, P y ≤ Q y + c * (I*T) / 2)
    (h₃ : (∑ y ∈ Y, Q y) ≤ s * I * (F * m + δ * c / 4 * T)) :
    δ * c / 4 * s * T ≤ F * s * m + D * ∑ y ∈ Y, H y := by
  have ht : ∀ y ∈ Y, c * (I*T) / 2 ≤ Q y + D * I * H y := fun y hy => by
    linarith only [h₁ y hy,h₂ y hy]
  have h := Finset.card_nsmul_le_sum Y _ _ ht
  rw [nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have h' := (mul_le_mul_of_nonneg_right hY (show 0 ≤ c * (I*T) / 2 by positivity)).trans h
  apply le_of_mul_le_mul_left _ hI
  linarith only [h',h₃]

variable {ν : State}

theorem of_estimates_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hp : PatchBoundAt ρ ν)
    (ht : TripleBoundAt ρ ν) (he : ExposureAt ρ ν) (hr : Reflection ν) : TwoScaleAt ρ ν := by
  intro C hC
  obtain ⟨δ,c,D,hδ,hc,hD,hp⟩ := hp C hC
  obtain ⟨K,hK,ht⟩ := ht C hC δ hδ
  have hb : 0 < B ν 1 := Qualification.amplitude_pos hν _
  have hC' := zero_lt_one.trans_le hC
  have hL : 0 < δ*c/4 := by positivity
  obtain ⟨F,hF,hf⟩ := first_bound_at ρ hK (div_pos hb hC') hL
  refine ⟨(δ * (δ*c/4) / (F/δ+D))^2,by positivity,?_⟩
  filter_upwards [hp,ht] with i hi hi'
  intro j hij h w hw
  obtain ⟨U,V,Y,hU,hV,hY,hpatch⟩ := hi j hij h
  have hsep : 4 * 2^i ≤ 2^j := by
    rw [show 4 * 2^i = 2^(i+2) by ring]
    exact Nat.pow_le_pow_right (by decide) hij
  have h₀ : 0 < 2^i := by positivity
  have h₁ : 0 < 2^j := by positivity
  refine window_lower hν h₁ h₀ hδ hF hD hL (U := U) (V := V) (Y := Y)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hU)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hV)
    (fun u hu v hv => (hpatch u hu v hv).1) ?_ hr hsep hw
  intro u hu v hv
  obtain ⟨ha,hy⟩ := hpatch u hu v hv
  let I := unit ν (2^i) (2^j)
  let T := A ν (2^j) * B ν (2^j)
  let x := far (2^j)
  have hI : 0 < I := unit_pos hν h₀ h₁
  have hT : 0 < T := mul_pos (A_pos hν h₁) (Qualification.amplitude_pos hν _)
  have heq : A ν (2^i) * B ν (2^j)^2 = I*T := by
    have := A_pos hν h₁
    unfold T I unit
    field_simp
  rw [heq] at hy
  have ht' := hi' j hij h
  let L := K * T * (((2:ℝ)^i)^(ρ.val:ℝ) * I)^3
  obtain ⟨Ω,inst,μ,fin,W,hm,h₄,h₅⟩ :=
    he x u v Y (2^i) L (by unfold L; positivity)
      (ht' u v Y ha) (ht' v u Y ha.swap) (c * (I*T) / 2) (by positivity)
  have hl : B ν 1 / C ≤ ((2^i:ℕ):ℝ)^(ρ.val:ℝ) * I := by
    simpa only [Nat.cast_pow,Nat.cast_two] using unit_floor_at hν hC h
  have h₆ : NearLeg.MarkedLaw μ W Y 3 (2^i) (ρ.val)
      (max (K*T*(((2^i:ℕ):ℝ)^(ρ.val:ℝ)*I)^3) (H ν x u v)) := by
    rw [Nat.cast_pow,Nat.cast_two]
    exact h₅
  exact absorb hc hI hT (by simpa only [Nat.cast_pow,Nat.cast_two] using hY)
    hy h₄ (hf h₀ ha.near hT hI hl hm h₆)

theorem of_estimates (hν : IsFreeBoundaryState betaChi ν) (hp : PatchBound ν)
    (ht : TripleBound ν) (he : Exposure ν) (hr : Reflection ν) : TwoScale ν := by
  have hpat : PatchBoundAt Slope.base ν := by
    intro C hC
    obtain ⟨δ,c,D,hδ,hc,hD,h⟩ := hp C hC
    refine ⟨δ,c,D,hδ,hc,hD,?_⟩
    filter_upwards [h] with i hi j hij hg
    exact hi j hij hg.original
  have htri : TripleBoundAt Slope.base ν := by
    intro C hC δ hδ
    obtain ⟨K,hK,h⟩ := ht C hC δ hδ
    refine ⟨K,hK,?_⟩
    filter_upwards [h] with i hi j hij hg u v Y ha
    exact hi j hij hg.original u v Y ha
  intro C hC
  obtain ⟨c,hc,h⟩ := of_estimates_at Slope.base hν hpat htri he hr C hC
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with i hi j hij hg
  exact hi j hij hg.at_base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
