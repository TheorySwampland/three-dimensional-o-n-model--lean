module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Charge

/-! Merge only choices that occur in a given alarm product. The observations are recentered, never resampled, and disjointness preserves their exact count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory Real
open Frontier (Bounded reading moment total bounded_reading)
open scoped Classical

variable {Ω I T : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : I → Bundle Ω} {s : Finset I} {q δ e : ℝ}

omit [IsProbabilityMeasure μ] in
theorem merged {Z : T → Ω → ℝ} {t : Pick B} {V : I → Finset T}
    (hp : ∀ i, (B i).q = q) (hv : (s : Set I).PairwiseDisjoint V)
    (hs : ∀ i ∈ s, (V i).card = (t i).card)
    (he : ∀ i ∈ s, ∀ x, reading (V i) Z x = (B i).read (t i) x)
    (h : moment μ Z (s.biUnion V) ≤ q^(s.biUnion V).card) :
    (∫ x, picked B s (fun _ => 1) t x ∂μ) ≤ 1 * ∏ i ∈ s, (B i).price (t i) := by
  rw [one_mul]
  have ha : picked B s (fun _ => 1) t = reading (s.biUnion V) Z := by
    funext x
    rw [picked,one_mul,reading,prod_biUnion hv]
    exact prod_congr rfl fun i hi => (he i hi x).symm
  rw [ha]
  refine h.trans_eq ?_
  rw [card_biUnion hv,← Finset.prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i hi => by rw [Bundle.price,hp,hs i hi]

theorem all_choices (he : 0 ≤ e) (hd : 0 ≤ δ)
    (hδ : ∀ i, total (B i).lists (B i).q ≤ δ)
    (h : ∀ s : Finset I, exp e * δ^s.card < 1 → Test μ B s (fun _ => 1) 1)
    (s : Finset I) :
    moment μ (fun i => (B i).score) s ≤ exp e * δ^s.card := by
  rcases le_or_gt 1 (exp e * δ^s.card) with hs|hs
  · refine le_trans ?_ hs
    have hu := bounded_reading (I := s) fun i _ => (B i).unit
    exact (integral_mono (hu.integrable μ) (integrable_const (1:ℝ)) hu.upper).trans_eq
      (by simp)
  have hw : Bounded (fun _ : Ω => (1:ℝ)) :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr he) (pow_nonneg hd _))
  simpa only [one_mul,moment] using (h _ hs).bound hd hδ hw zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
