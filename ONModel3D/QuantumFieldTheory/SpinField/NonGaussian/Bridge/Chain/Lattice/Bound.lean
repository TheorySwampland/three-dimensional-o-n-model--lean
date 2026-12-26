module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Move

/-! Uniform bounds for windowed readings with one fixed site. The site ranges over a compact set and keeps a fixed distance from the profiles named in each statement. The bounds hold in every box and for every scale of the long record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel kernel_nonneg)
open Harmonic.Limit (Joint)
open Harmonic.Spatial (point index point_dist)
open Harmonic.Volume (major)
open Qualification (amplitude amplitude_pos)
open scoped Topology
variable {κ l ι : Type} [Fintype κ] [Fintype l] {f : Filter ι} {v : ι → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t M : ℝ} {n L : ℕ} {a b ψ ψ' : Point 2 → ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

/-- One integrable envelope bounds a smeared word for every position of the fixed labels. -/
theorem smear_envelope (hν : IsFreeBoundaryState betaChi ν) {p : κ → Point 2 → ℝ} (hp : ∀ k, Bump (p k) M L)
    (hM : 0 ≤ M) (q : κ ⊕ l → Label) (z : l → Site) {B : (κ → Point 2) → ℝ}
    (hB : IntegrableOn B (Metric.closedBall 0 ((L:ℝ)+1))) (hB₀ : 0 ≤ B)
    (hb : ∀ᵐ X : κ → Point 2, (∀ k, p k (point n (cells n X k)) ≠ 0) →
      kernel ν (2^n) q (Sum.elim (cells n X) z) ≤ B X) :
    smear ν n p q z ≤ M^Fintype.card κ * ∫ X in Metric.closedBall (0 : κ → Point 2) ((L:ℝ)+1), B X := by
  let K := Metric.closedBall (0 : κ → Point 2) ((L:ℝ)+1)
  obtain ⟨h₁,h₂⟩ := smear_eq (ν := ν) n (fun k => (hp k).support) q z
  rw [h₂,← integral_const_mul]
  have hz : ∀ X ∉ K, integrand ν n p q z (cells n X) = 0 := by
    intro X hX
    by_contra h0
    refine hX (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_))
    have hk : p k (point n (cells n X k)) ≠ 0 := fun hk => h0 (by
      rw [integrand,Finset.prod_eq_zero (Finset.mem_univ k) hk,zero_mul])
    have h₃ := (hp k).support _ hk
    have h₄ := (Harmonic.Volume.snap n (X k)).trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)) : Harmonic.Spatial.unit n ≤ 1)
    have h₅ := norm_sub_norm_le (X k) (point n (cells n X k))
    rw [norm_sub_rev] at h₅
    change ‖point n (cells n X k)-X k‖ ≤ 1 at h₄
    linarith only [h₃,h₄,h₅]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine setIntegral_mono_ae h₁.integrableOn (hB.const_mul _) ?_
  filter_upwards [hb] with X hX
  by_cases h0 : ∏ k, p k (point n (cells n X k)) = 0
  · rw [integrand,h0,zero_mul]
    exact mul_nonneg (by positivity) (hB₀ X)
  refine mul_le_mul ?_ (hX fun k => Finset.prod_ne_zero_iff.mp h0 k (Finset.mem_univ k)) (kernel_nonneg hν ..)
    (by positivity)
  rw [← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun k _ => (hp k).nonneg _) fun k _ => (hp k).upper _

theorem separate {y w : Site} (h : t ≤ dist (point n y) (point n w)) : t*(2:ℝ)^n ≤ dist y w := by
  rwa [point_dist,le_div_iff₀ (by positivity)] at h

/-- Two arbitrary legs at a double site away from their windows. -/
theorem cross_bound_on {P : ℕ → Prop} (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hp : ∀ k, Bump (![a,b] k) M L) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in f, ∀ (Λ : Finset Site) (z : Unit → ↥Λ), (z ()).val ∈ box (L*2^(v i)) →
      (∀ k Y, ![a,b] k Y ≠ 0 → t ≤ dist Y (point (v i) (z ()).val)) →
        reading Λ ν (v i) ![a,b] crossLabel z ≤ K*amplitude ν (2^(v i)) := by
  have hν := h.free
  obtain ⟨c,K,hc,hK,hu⟩ := unitary_on h hw hv hη hη' ht L
  refine ⟨M^2*∫ _ in Metric.closedBall (0 : Fin 2 → Point 2) ((L:ℝ)+1), K,
    mul_nonneg (by positivity) (integral_nonneg fun _ => hK.le),?_⟩
  filter_upwards [hu] with i hU Λ z hz hs
  have hG := mul_pos (Threshold.axial_pos hν (2^(v i))) (amplitude_pos hν (2^(v i)))
  have hm := smear_envelope (n := v i) hν hp hM crossLabel (fun j => (z j).val) (B := fun _ => K)
    (integrableOn_const measure_closedBall_lt_top.ne) (fun _ => hK.le) (.of_forall fun X hX => by
      rw [cross_kernel hν,div_le_iff₀ hG]
      exact hU.vertex _ ((hp 0).lattice (hX 0)) _ ((hp 1).lattice (hX 1)) _ hz (separate (hs 0 _ (hX 0)))
        (separate (hs 1 _ (hX 1))))
  refine (reading_le hν hp z).trans ?_
  have hn : Harmonic.norm ν (2^(v i)) (crossLabel ∘ Sum.inr) = amplitude ν (2^(v i)) := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_unique]
    rfl
  rw [hn,mul_comm]
  exact mul_le_mul_of_nonneg_right hm (amplitude_pos hν _).le

theorem cross_bound (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hp : ∀ k, Bump (![a,b] k) M L) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in f, ∀ (Λ : Finset Site) (z : Unit → ↥Λ), (z ()).val ∈ box (L*2^(v i)) →
      (∀ k Y, ![a,b] k Y ≠ 0 → t ≤ dist Y (point (v i) (z ()).val)) →
        reading Λ ν (v i) ![a,b] crossLabel z ≤ K*amplitude ν (2^(v i)) :=
  cross_bound_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht hp hM

/-- Two smeared marks and two legs at a double site. Marks may overlap, legs may overlap. -/
theorem triple_reading_on {P : ℕ → Prop} (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hp : ∀ k, Bump (![ψ,ψ',a,b] k) M L) (hM : 0 ≤ M)
    (hs : ∀ j k : Fin 2, ∀ Y Z, ![ψ,ψ'] j Y ≠ 0 → ![a,b] k Z ≠ 0 → t ≤ dist Y Z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in f, ∀ (Λ : Finset Site) (z : Unit → ↥Λ), (z ()).val ∈ box (L*2^(v i)) →
      (∀ j Y, ![ψ,ψ'] j Y ≠ 0 → t ≤ dist Y (point (v i) (z ()).val)) →
        reading Λ ν (v i) ![ψ,ψ',a,b] tripleLabel z ≤ K*amplitude ν (2^(v i)) := by
  have hν := h.free
  obtain ⟨c,K,hc,hK,hu⟩ := unitary_on h hw hv hη hη' ht L
  let D := 4*K^3*(2*K+1)/c^2
  have hD : 0 ≤ D := by positivity
  refine ⟨M^4*∫ _ in Metric.closedBall (0 : Fin 4 → Point 2) ((L:ℝ)+1), D,
    mul_nonneg (by positivity) (integral_nonneg fun _ => hD),?_⟩
  filter_upwards [hu] with i hU Λ z hz hx
  have hG : 0 < amplitude ν (2^(v i))^3*axial ν (2^(v i)) :=
    mul_pos (pow_pos (amplitude_pos hν _) 3) (Threshold.axial_pos hν _)
  have hm := smear_envelope (n := v i) hν hp hM tripleLabel (fun j => (z j).val) (B := fun _ => D)
    (integrableOn_const measure_closedBall_lt_top.ne) (fun _ => hD) (.of_forall fun X hX => by
      rw [triple_kernel hν,div_le_iff₀ hG]
      refine hU.triple_le hν hc hK ((hp 0).lattice (hX 0)) ((hp 1).lattice (hX 1)) hz ((hp 2).lattice (hX 2))
        ((hp 3).lattice (hX 3)) fun w hw => ?_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨separate (hx 0 _ (hX 0)),separate (hx 1 _ (hX 1))⟩
      · exact ⟨separate (hs 0 0 _ _ (hX 0) (hX 2)),separate (hs 1 0 _ _ (hX 1) (hX 2))⟩
      · exact ⟨separate (hs 0 1 _ _ (hX 0) (hX 3)),separate (hs 1 1 _ _ (hX 1) (hX 3))⟩)
  refine (reading_le hν hp z).trans ?_
  have hn : Harmonic.norm ν (2^(v i)) (tripleLabel ∘ Sum.inr) = amplitude ν (2^(v i)) := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_unique]
    rfl
  rw [hn,mul_comm]
  exact mul_le_mul_of_nonneg_right hm (amplitude_pos hν _).le

theorem triple_reading (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hp : ∀ k, Bump (![ψ,ψ',a,b] k) M L) (hM : 0 ≤ M)
    (hs : ∀ j k : Fin 2, ∀ Y Z, ![ψ,ψ'] j Y ≠ 0 → ![a,b] k Z ≠ 0 → t ≤ dist Y Z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in f, ∀ (Λ : Finset Site) (z : Unit → ↥Λ), (z ()).val ∈ box (L*2^(v i)) →
      (∀ j Y, ![ψ,ψ'] j Y ≠ 0 → t ≤ dist Y (point (v i) (z ()).val)) →
        reading Λ ν (v i) ![ψ,ψ',a,b] tripleLabel z ≤ K*amplitude ν (2^(v i)) :=
  triple_reading_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht hp hM hs

/-- One smeared mark and one leg of each sign at a double site. The legs may overlap. -/
theorem mixed_reading_on {P : ℕ → Prop} (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hp : ∀ k, Bump (![ψ,a,b] k) M L) (hM : 0 ≤ M)
    (hb : ∀ Y Z, b Y ≠ 0 → ψ Z ≠ 0 → t ≤ dist Y Z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in f, ∀ (Λ : Finset Site) (z : Unit → ↥Λ), (z ()).val ∈ box (L*2^(v i)) →
      (∀ Y, ψ Y ≠ 0 ∨ a Y ≠ 0 → t ≤ dist Y (point (v i) (z ()).val)) →
        reading Λ ν (v i) ![ψ,a,b] mixedLabel z ≤ K*amplitude ν (2^(v i)) := by
  have hν := h.free
  obtain ⟨c,K,hc,hK,hu⟩ := unitary_on h hw hv hη hη' ht L
  obtain ⟨C,hC,hpair⟩ := pair_bound hν hη.le
  let D := (K^2+K^3)/c
  have hD : 0 < D := by positivity
  let B : (Fin 3 → Point 2) → ℝ := fun Y => D*(1+major (9*C) (Y 1-Y 2))
  have hB₀ : 0 ≤ B := fun Y => by
    change 0 ≤ D*(1+major (9*C) (Y 1-Y 2))
    unfold major
    positivity
  have hB : IntegrableOn B (Metric.closedBall 0 ((L:ℝ)+1)) :=
    ((integrableOn_const (measure_closedBall_lt_top.ne)).add (integrable_last _ _)).const_mul D
  refine ⟨M^3*∫ Y in Metric.closedBall (0 : Fin 3 → Point 2) ((L:ℝ)+1), B Y,
    mul_nonneg (by positivity) (integral_nonneg hB₀),?_⟩
  filter_upwards [hu,h.grows.eventually hpair,h.selected] with i hU hq hsel Λ z hz hx
  have hA := Threshold.axial_pos hν (2^(v i))
  have hG : 0 < amplitude ν (2^(v i))^2*axial ν (2^(v i)) := mul_pos (pow_pos (amplitude_pos hν _) 2) hA
  have hm := smear_envelope (n := v i) hν hp hM mixedLabel (fun j => (z j).val) hB hB₀ (by
    filter_upwards [ae_separated (κ := Fin 3) (l := Empty) (Z := Empty.elim) fun j => j.elim] with X hX hY
    rw [mixed_kernel hν,div_le_iff₀ hG]
    have hm := hU.mixed_le hν hc hK ((hp 0).lattice (hY 0)) hz ((hp 1).lattice (hY 1)) ((hp 2).lattice (hY 2))
      (separate (hx _ (.inl (hY 0)))) (separate (hb _ _ (hY 2) (hY 0))) (separate (hx _ (.inr (hY 1))))
    have hne : X 1 ≠ X 2 := fun he => absurd ((Sum.elim_injective.mp hX).1 he) (by decide)
    have hc := pair_cells hC (hq hsel) hne
    rw [div_le_iff₀ hA] at hc
    refine hm.trans ?_
    have h₃ := mul_le_mul_of_nonneg_left hc (mul_nonneg hD.le (sq_nonneg (amplitude ν (2^(v i)))))
    change D*(amplitude ν (2^(v i))^2*(axial ν (2^(v i))+twoPoint ν (index (v i) (X 1)-index (v i) (X 2)))) ≤
      D*(1+major (9*C) (X 1-X 2))*(amplitude ν (2^(v i))^2*axial ν (2^(v i)))
    linarith only [h₃])
  refine (reading_le hν hp z).trans ?_
  have hn : Harmonic.norm ν (2^(v i)) (mixedLabel ∘ Sum.inr) = amplitude ν (2^(v i)) := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_unique]
    rfl
  rw [hn,mul_comm]
  exact mul_le_mul_of_nonneg_right hm (amplitude_pos hν _).le

theorem mixed_reading (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hp : ∀ k, Bump (![ψ,a,b] k) M L) (hM : 0 ≤ M)
    (hb : ∀ Y Z, b Y ≠ 0 → ψ Z ≠ 0 → t ≤ dist Y Z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in f, ∀ (Λ : Finset Site) (z : Unit → ↥Λ), (z ()).val ∈ box (L*2^(v i)) →
      (∀ Y, ψ Y ≠ 0 ∨ a Y ≠ 0 → t ≤ dist Y (point (v i) (z ()).val)) →
        reading Λ ν (v i) ![ψ,a,b] mixedLabel z ≤ K*amplitude ν (2^(v i)) :=
  mixed_reading_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht hp hM hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
