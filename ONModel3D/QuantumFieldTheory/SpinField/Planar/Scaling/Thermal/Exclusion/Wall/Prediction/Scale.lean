module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Unit

/-! The rare-event criterion uses only the original free cube of
radius four times the measured length. It is transported to each fixed
physical radius by the thermal lower power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory Filter Critical Critical.Interaction
open NonGaussian (betaChi)
open Stress.Fixed (prediction prediction_smul)
open Stress.Fixed.Construction (freeCube)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {s : Set ℝ}

theorem Rare.event {r : ℕ} {F : Probe} {ε δ : ℝ} (h : Rare r F ε δ) :
    Event r F ε δ := by
  classical
  intro E he hs
  let H := E.indicator (fun _ => (1 : ℝ))
  have hH : Test r H := by
    refine ⟨measurable_const.indicator he.1, ?_, fun σ => ?_⟩
    · intro σ τ hστ
      simp only [H, Set.indicator]
      exact if_congr (he.2 σ τ hστ) rfl rfl
    · by_cases hσ : σ ∈ E <;> simp [H,hσ]
  have hsize : size r H = (freeCube r).toMeasure.real E := by
    have ha : (fun σ => |H σ|) = H := by
      funext σ
      by_cases hσ : σ ∈ E <;> simp [H,hσ]
    rw [size, ha]
    simp only [H, integral_indicator_const _ he.1, smul_eq_mul, mul_one]
  have hp : pair r F H = ∫ σ in E, F σ ∂(freeCube r).toMeasure := by
    rw [pair, ← integral_indicator he.1]
    exact integral_congr_ae (.of_forall fun σ => by
      by_cases hσ : σ ∈ E <;> simp [H,hσ])
  exact hp ▸ h _ hH (hsize.trans_le hs)

/-- Testing the signed response at unit relative radius already controls
all rare events on the original wall. -/
theorem Response.smallEvents (h : Response atTop ν id)
    (hν : IsFreeBoundaryState betaChi ν) : SmallEvents ν := by
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h 1 zero_lt_one ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with r hr
  simp only [id_eq, one_mul, Nat.floor_natCast] at hr
  intro E hm hs
  have hp := Unit.p_pos hν r
  have hb := hr.event E hm hs
  unfold normalized at hb
  rw [integral_div, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hb
  exact hb

private theorem scaled_bound {r n : ℕ} {C H : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hc : Unit.p ν r / Unit.p ν n ≤ C)
    (hb : prediction (normalized ν r) r ≤ H) :
    prediction (normalized ν n) r ≤ C * H := by
  have h₁ := Unit.p_pos hν r
  have h₂ := Unit.p_pos hν n
  have hu : normalized ν n = (Unit.p ν r / Unit.p ν n) • normalized ν r := by
    funext σ
    simp only [normalized, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_cancel₀ _ h₁.ne']
  rw [hu, prediction_smul, abs_of_pos (div_pos h₁ h₂)]
  exact mul_le_mul hc hb (Stress.Fixed.prediction_nonneg ..) ((div_pos h₁ h₂).le.trans hc)

/-- No mixed-word estimate is needed to propagate the one-scale
criterion to the particular filter of the source experiment. -/
theorem SmallEvents.response (h : SmallEvents ν)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hl : ∀ᶠ M : ℕ in atTop, ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Thermal.Dose.Prediction.Local ν (Unit.T ν) M R 12 k (11/4) H)
    (hn : Tendsto n l atTop) : Response l ν n := by
  rw [response_iff hn, axis_iff hn]
  intro ρ hρ ε hε
  obtain ⟨M,k,_,H,hH,hM⟩ := hl.exists
  obtain ⟨C,hC,hc⟩ := ratio_bound hν hS hp hs he hρ
  obtain ⟨δ,hδ,hd⟩ := h.normalized_event hν (by positivity : 0 < ε/2/C)
  let D := (1 + C*H) / δ
  have hD : 0 < D := by unfold D; positivity
  have hle : C * H / D ≤ δ := (div_le_iff₀' hD).mpr (by
    unfold D
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith)
  have hr := (tendsto_nat_floor_mul_atTop _ hρ).comp hn
  refine ⟨D,hD.le,?_⟩
  filter_upwards [hn.eventually hc, hr.eventually hM, hr.eventually hd,
    hr.eventually (eventually_ge_atTop k), hr.eventually_gt_atTop 0] with i hi hm hi' hk hpos
  have hv := scaled_bound hν hi (own_bound hm hpos hk)
  have hu := scale_event hν hi' hi
  rw [mul_div_cancel₀ _ hC.ne'] at hu
  exact (hu.excess_le hpos (normalized_bounded ν _) (normalized_local ν _ hpos) hv hD hle).trans_eq
    (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
