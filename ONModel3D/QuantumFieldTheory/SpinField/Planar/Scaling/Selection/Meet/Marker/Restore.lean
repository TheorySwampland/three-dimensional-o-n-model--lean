module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Point
import Mathlib.Tactic.Linarith

/-! The stationary terminal law supplies both the ordinary magnetic
moment and the stationary second moments in a mixed expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory WordJet Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Mixed sphere products can use the same annulus iteration even in
the presence of exact point legs. -/
theorem PointFamily.second {I : Type} [Fintype I] {e U : I → ℕ → Ω → ℝ}
    {A C ρ B : ℝ} {f : I → Ω → ℝ} (S : Finset I) (h : PointFamily μ e U A C ρ)
    (hm : ∀ i ∈ S, Measurable (f i)) (hf : ∀ i ∈ S, f i =ᵐ[μ] U i 0)
    (hb : C / (1 - A * ρ) ≤ B ^ 2) :
    Second μ (word S f) (B ^ S.card) := by
  have he : (fun x => word S f x ^ 2) =ᵐ[μ] fun x => (∏ i ∈ S, U i 0 x) ^ 2 := by
    filter_upwards [(eventually_all_finset S).mpr hf] with x hx
    exact congrArg (· ^ 2) (prod_congr rfl hx)
  have hi : Integrable (fun x => (∏ i ∈ S, U i 0 x) ^ 2) μ := by
    simpa only [weight, portions, Pi.zero_apply, range_zero, prod_empty, prod_const_one,
      one_mul] using (show Integrable (fun x => weight e U S 0 x) μ from h.integrable S 0)
  have hv : Measurable (word S f) := Finset.measurable_prod S hm
  refine ⟨(memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr (hi.congr he.symm), ?_⟩
  rw [integral_congr_ae he, ← pow_mul, mul_comm S.card 2, pow_mul]
  exact (h.subproduct S).trans (pow_le_pow_left₀ (div_nonneg h.cap (sub_pos.mpr h.small).le)
    hb _)

variable {t : Table} {q : Ω → t.Ω} {Y O : t.I → MeasurableSpace Ω} {V Ψ : t.I → Ω → ℝ}
    {K δ η B D c : ℝ} {J : ℕ}

/-- The stationary word and all its subproducts. The scalar cost for the
whole word includes all placements changed in the recovery. -/
structure Restored (t : Table) (z : ℝ) (J : ℕ) (B D c : ℝ) : Prop where
  subword : Subword t.atoms t.p t.legs (fun x i => (t.leg x i).F) (2*B)
  ordinary : |t.prediction - z| ≤ (2 * B * (1 + D)) ^ t.legs.card * exp (-c * J)

theorem Restored.second {z : ℝ} (h : Restored t z J B D c) (hb : 1 ≤ B)
    (ha : Subword t.atoms t.q t.legs
      (fun x i => |PowerSeries.coeff 0 (t.leg x i).f|) (2*B)) : t.Second (2*B) :=
  ⟨by linarith only [hb], ha, h.subword _ Subset.rfl⟩

/-- Read the stationary law on the actual finite terminal record. The
growth constants of normalizing pairs and the thickness of the ring are
charged before the number of legs is allowed to increase. -/
theorem Record.restore [DecidableEq t.I]
    (h : Record μ t q) (hr : Reads μ t q (predict μ Y V)) (hg : Ring μ Y O V K δ)
    (hb : 1 ≤ B) (hd : 0 ≤ D) (hc : 0 ≤ c)
    (hl : t.legs.card ≤ J) (hj : 1 ≤ (J : ℝ))
    {κ θ : ℝ} (hu : K ≤ exp (κ * J)) (hδ : δ ≤ exp (-θ * (J:ℝ)^3))
    (hj' : 2 * κ + c + 1 ≤ θ * J) (hη : 0 ≤ η) (hη' : η ≤ D * exp (-c * J))
    (he : ∀ i ∈ t.legs, Second μ (V i - Ψ i) η)
    (hs : ∀ S ⊆ t.legs, Second μ (word S V) (B ^ S.card))
    (hm : ∀ A ⊆ t.legs, ∀ i ∈ t.legs, i ∉ A →
      Second μ (rest t.legs A i V Ψ) (B ^ (t.legs.erase i).card)) :
    Restored t (∫ x, word t.legs Ψ x ∂μ) J B D c := by
  have hs₁ := separate_cost hl hj hc hg.lower hu hg.nonneg hδ hj'
  have hs₂ := hs₁.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Nat.cast_nonneg _)))
  refine ⟨h.subword hr (hg.subword hb hs₂ hs), ?_⟩
  rw [h.prediction hr]
  exact (hg.recover hb hη he hm).trans
    (restoration_cost hb hd (separate_first hg.lower hg.nonneg hs₁) hη')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
