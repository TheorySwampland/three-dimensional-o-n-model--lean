module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror.Power

/-! Retain finitely many Gram tolerances at each physical radius. The
vanishing mesh error and the large-scale covariance limit are taken
separately, so no uniform mesh rate is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror

open Filter Critical.Interaction
open scoped Topology

variable {L : ℕ → Row} {P Q : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole}
  {η B Δ : ℝ} {S : ℕ → ℝ}

theorem Positive.upper (h : Positive L G H A B) (hH : H.Inside)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P) (hn : ∀ᶠ i in atTop, 3 ≤ (L i).n)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ᶠ a in atTop,
      (fullPrediction (L a).β ((L a).radius (64*(2^j*x))) ((L a).probe G H x)) ^ 2 ≤
        B * covariance P G H A x (2^(j+j)*x) + ε := by
  filter_upwards [h j _ (half_pos hε),eventually_ge_atTop 1] with x hx hx'
  have ht := (tendsto_covariance hl G H A x (2^(j+j)*x)).const_mul B
  filter_upwards [hx,hn,ht.eventually_le_const (lt_add_of_pos_right _ (half_pos hε))]
    with a ha hmesh hu
  exact (ha.square hmesh hH hx').trans ((add_le_add hu (le_refl (ε/2))).trans_eq
    (by rw [add_assoc,add_halves]))

theorem Positive.diagonal (h : Positive L G H A B) (hH : H.Inside)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P) (hn : ∀ᶠ i in atTop, 3 ≤ (L i).n)
    (ho : Reheat.Orbit P G η) (hS : Tendsto S atTop atTop)
    (hq : HasFieldLimit atTop (zoom P G ∘ S) Q) (hΔ : Scales Q Δ) (j : ℕ) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ a in atTop, good i a) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : ℝ,
        Tendsto (whole (L ∘ v) G H S j ∘ φ) atTop (𝓝 w) →
        w^2 ≤ B * covariance Q (fun t => t^(-2*Δ)) H A 1 (2^(j+j)) := by
  let ε (k : ℕ) := 1 / ((k:ℝ)+1)
  let U (i a k : ℕ) :=
    (fullPrediction (L a).β ((L a).radius (64*(2^j*S i))) ((L a).probe G H (S i)))^2 ≤
      B * covariance P G H A (S i) (2^(j+j)*S i) + ε k
  let good (i a : ℕ) := ∀ k ≤ i, (∀ᶠ n in atTop, U i n k) → U i a k
  have hg (i : ℕ) : ∀ᶠ a in atTop, good i a := by
    refine (eventually_all_finite (Set.finite_Iic i)).mpr fun k _ => ?_
    by_cases hk : ∀ᶠ n in atTop, U i n k
    · exact hk.mono fun _ ha _ => ha
    exact Eventually.of_forall fun _ ha => (hk ha).elim
  refine ⟨good,hg,fun v hv φ hφ w hw => ?_⟩
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := ht.const_add (B * covariance Q (fun t => t^(-2*Δ)) H A 1 (2^(j+j)))
  rw [add_zero] at hu
  apply ge_of_tendsto hu
  refine Eventually.of_forall fun k => ?_
  have hc := ((reflected_limit ho hS hq hΔ H A j).comp hφ.tendsto_atTop).const_mul B
  refine le_of_tendsto_of_tendsto (hw.pow 2) (hc.add_const (ε k)) ?_
  have he : ∀ᶠ i in atTop, ∀ᶠ a in atTop, U i a k :=
    hS.eventually (h.upper hH hl hn j (by unfold ε; positivity : 0 < ε k))
  filter_upwards [hφ.tendsto_atTop.eventually he,hφ.tendsto_atTop.eventually_ge_atTop k]
    with i hi hk
  exact hv (φ i) k hk hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror
end
