module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Tests

/-! The Gram and radial readings give one contraction for each cluster
law. Retain these readings, the inner moment and the four-arm tables on
the same diagonal before selecting a limit of the whole-state prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror

open Filter Critical.Interaction Magnify
open scoped Topology

variable {L : ℕ → Row} {P : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole}
  {E : FieldLaw 2 → ℝ} {η α B C D K M U : ℝ} {n : ℕ}

private theorem bounded_whole (h : ∀ᶠ i in atTop, Ready (L i) C M) (hC : 0 < C)
    (hH : H.Inside) {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) {j : ℕ}
    (hb : ∀ᶠ i in atTop, front L G H S j i ≤ U) :
    IsBoundedUnder (· ≤ ·) atTop (whole L G H S j) := by
  have hr : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ (2:ℝ)^j * S i :=
    (hS.eventually_ge_atTop 1).mono fun _ hi =>
      ⟨hi, le_mul_of_one_le_left (zero_le_one.trans hi) (one_le_pow₀ one_le_two)⟩
  have hu := whole_bounded (x := fun i => 2^j*S i) (r := S) (z := fun _ => 1)
    h hC G hH hr (fun _ => zero_le_one) (by
      simp only [one_mul]
      exact isBoundedUnder_of_eventually_le hb)
  simp only [one_mul] at hu
  exact hu

theorem comparison (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (ho : Reheat.Orbit P G η) (hs : ∀ Q ∈ cluster P G, ∃ Δ, Scales Q Δ)
    (hH : H.Inside) (hα : 0 < α) (hD : 0 ≤ D) (hR : Expansion P G E H A α D)
    (hB : 0 ≤ B) (h : Positive L G H A B) (hK : 1 ≤ K) (hk : Cutoff L P G K n)
    (hC : 0 < C) (hM : 0 < M) (hc : ∀ᶠ i in atTop, Ready (L i) C M)
    (hu : Initial L G H U) :
    ComparisonAtScale L P G E H := by
  obtain ⟨W,_,hw⟩ := hR.uniform ho hs hα hD
  let D₀ := max 1 (B*W)
  have hd : 1 ≤ D₀ := le_max_left _ _
  have hd' : B*W ≤ D₀^2 := (le_max_right _ _).trans (by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans hd) hd)
  refine ⟨M*K, by positivity, D₀, hd, max 7 n, fun Q hQ Δ hΔ =>
    ⟨ℝ, inferInstance, inferInstance, line (E Q) hd, ?_⟩⟩
  intro S hS hq j b hb
  obtain ⟨g,hg,hg'⟩ := hk Q hQ Δ hΔ S hS hq
  obtain ⟨f,hf,hf'⟩ := h.diagonal hH hl (hc.mono fun _ hi => hi.mesh) ho hS hq hΔ j
  refine ⟨fun i a => g i a ∧ f i a ∧ (1 ≤ S i → (L a).cost G H (S i) (2^j*S i) ≤ U),
    fun i => (hg i).and ((hf i).and (retain hu S j i)), ?_⟩
  intro v hv hvt
  have hm : ∀ᶠ i in atTop, front (L ∘ v) G H S j i ≤ U :=
    (hS.eventually_ge_atTop 1).mono fun i hi => (hv i).2.2 hi
  have ht := hvt.eventually hc
  obtain ⟨w,hw',φ,hφ,hwφ⟩ := select (fun _ => fullPrediction_nonneg ..)
    (bounded_whole ht hC hH hS hm)
  have ha := hg' v (fun i => (hv i).1) hvt
  refine ⟨φ,hφ,ha.front_comp hK ht hC hM hH hS hb hm hφ.tendsto_atTop,?_⟩
  have hb' := hf' v (fun i => (hv i).2.1) φ hφ w hwφ
  have hy := hb'.trans (mul_le_mul_of_nonneg_left (hw Q hQ Δ hΔ j) hB)
  rw [← mul_assoc] at hy
  obtain ⟨F,hF,he⟩ := read_line (e := E Q) (j := j) hd hw'
    (hy.trans (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)))
  exact ⟨F,hF,he ▸ hwφ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror
end
