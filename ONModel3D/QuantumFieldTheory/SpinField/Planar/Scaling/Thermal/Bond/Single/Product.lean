module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Shape

/-! Three nested one-end predictions have an exact product identity.
The arbitrary signs of the middle approximation cancel. This
determines the signed dilation profile before proving positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {A : Annulus} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {Δ k a b c : ℝ}

private theorem triple (hν : IsFreeBoundaryState betaChi ν)
    (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) (p q r : ℝ) (hq : |q| = 1) :
    ⟪p • near ν a n,q • near ν b n⟫_ℝ * ⟪q • near ν b n,r • near ν c n⟫_ℝ =
      ⟪p • near ν a n,r • near ν c n⟫_ℝ := by
  have h₁ : width a n ≤ width b n := by unfold width; gcongr
  have h₂ : width b n ≤ width c n := by unfold width; gcongr
  have hq' : q^2 = 1 := by rw [← sq_abs,hq,one_pow]
  simp only [near,real_inner_smul_left,real_inner_smul_right,direction_nested hν h₁,
    direction_nested hν h₂,direction_nested hν (h₁.trans h₂)]
  rw [show ∀ x y : ℝ, q * (p * x) * (r * (q * y)) = r * (p * (q^2 * (y*x))) by
    intros; ring, hq',one_mul,div_mul_div_cancel₀ (D_pos hν _).ne']

variable (h : Shape A Q Δ k) (hl : A.Converges Q)

include h hl in
theorem Shape.projective (ht : A.Transfer ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (ha : 0 < a) :
    ∃ c : ℕ → ℝ, (∀ i, |c i| = 1) ∧
      Strong hS f hup (fun i => c i • near ν a (u i)) (A.sphere Q a) := by
  refine Projective.orient ?_ (fun _ => norm_direction hν _ _) hc
  intro ε hε
  obtain ⟨m,hm,hm'⟩ := ((Metric.tendsto_nhds.mp (hl ha) _ hε).and
    (ht.approximate_at hν hu hc (h.align ha) ha hε)).exists
  exact ⟨A.outer a m,by rwa [← dist_eq_norm,dist_comm],hm'⟩

variable (ht : A.Transfer ν hS f hup) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q))

include h hl ht hν hu hc

theorem Shape.multiply (ha : 1 ≤ a) (hb : 1 ≤ b) :
    overlap A Q (a*b) = overlap A Q a * overlap A Q b := by
  have ha' := zero_lt_one.trans_le ha
  have hab := le_mul_of_one_le_right ha'.le hb
  have hp := ha'.trans_le hab
  obtain ⟨x,_,hx⟩ := h.projective hl ht hν hu hc zero_lt_one
  obtain ⟨y,hy',hy⟩ := h.projective hl ht hν hu hc ha'
  obtain ⟨z,_,hz⟩ := h.projective hl ht hν hu hc hp
  have he := tendsto_nhds_unique_of_eventuallyEq
    ((hx.inner hc hy).mul (hy.inner hc hz)) (hx.inner hc hz)
    (Eventually.of_forall fun i => triple hν ha hab (u i) (x i) (y i) (z i) (hy' i))
  rw [h.product hl ha' hp,mul_div_cancel_left₀ _ ha'.ne'] at he
  exact he.symm

theorem Shape.positive_overlap (hk : 0 < k) (ha : 1 ≤ a) : 0 < overlap A Q a := by
  have hm {s t : ℝ} (hs : 1 ≤ s) (ht' : 1 ≤ t) := h.multiply hl ht hν hu hc hs ht'
  have hw : overlap A Q 1 = 1 := by
    rw [overlap,real_inner_self_eq_norm_sq]
    exact tendsto_nhds_unique ((hl one_pos).norm.pow 2) h.aligned.norm_sq
  have hd (n : ℕ) : 0 < overlap A Q (2^n) := by
    induction n with
    | zero => rw [pow_zero,hw]; exact one_pos
    | succ n ih =>
      rw [pow_succ,hm (one_le_pow₀ one_le_two) one_le_two,h.adjacent_eq hl]
      exact mul_pos ih hk
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a one_lt_two
  have ha' := zero_lt_one.trans_le ha
  have he := hm ha ((one_le_div ha').mpr hn.le)
  rw [mul_div_cancel₀ _ ha'.ne'] at he
  have hnz : overlap A Q a ≠ 0 := left_ne_zero_of_mul (he.symm.trans_ne (hd n).ne')
  have hr : 1 ≤ Real.sqrt a := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha
  have hs := hm hr hr
  rw [Real.mul_self_sqrt ha'.le] at hs
  exact lt_of_le_of_ne ((mul_self_nonneg _).trans_eq hs.symm) hnz.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
