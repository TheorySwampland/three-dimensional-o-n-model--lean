module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Cell

/-! The parent cells form a partition of the original endpoint set.
No new normalization is performed at the beginning of an interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open MeasureTheory Wave Budget Bridge
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A δ r : ℝ} {k₀ k J N n : ℕ} {s : Segment}
    {L M : List Segment} {I : Type} {loc : I → Site} {b x : I} {w p : List I}
    {ω : Table}

variable {E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {a : I} {T : Finset I} {R : ℝ≥0∞}

def cell (loc : I → Site) (s : Segment) (T : Finset I) (x : I) :=
  T.filter fun b => tile s.v (loc b) = tile s.v (loc x)

theorem partition_row (n : ℕ) (V : I → List I → ℝ≥0∞) (T : Finset I) :
    (∑ d ∈ T.image (fun b => tile n (loc b)),
      row g 1 a (T.filter fun b => tile n (loc b) = d) V) = row g 1 a T V :=
  Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image.mpr ⟨z,hz,rfl⟩) _

theorem over_cells (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hK : 8 ≤ K)
    (ha : ∀ x ∈ T, ¬parent loc K s x a)
    (h : ∀ x ∈ T, ∀ j q, Entered g 1 (parent loc K s x) j q →
      row g q j (cell loc s T x) (chance loc K A δ r k₀ k (L ++ s::M) s ω) ≤
        R * row g q j (cell loc s T x) 1) :
    let W := incoming loc K A δ r k₀ k L s M ω
    row g 1 a T (fun b w => W b w * chance loc K A δ r k₀ k (L ++ s::M) s ω b w) ≤
      R * row g 1 a T W := by
  intro W
  rw [← partition_row (loc := loc) s.v _ T,← partition_row (loc := loc) s.v W T,Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
  exact cell_step hL hk₀ hk hK (ha x hx) (fun _ hb => (Finset.mem_filter.mp hb).2) (h x hx)

theorem stage (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ r) (hK : 8 ≤ K)
    (ha : ∀ x ∈ T, ¬parent loc K s x a) (hR : R ≠ ⊤)
    (h : ∀ ω : Table, ∀ x ∈ T, ∀ j q, Entered g 1 (parent loc K s x) j q →
      row g q j (cell loc s T x) (chance loc K A δ r k₀ k (L ++ s::M) s ω) ≤
        R * row g q j (cell loc s T x) 1) :
    let H := events loc K A δ k₀ k (L ++ s::M)
    total law T (ordinary g 1 a) (weight r (L ++ [s]) H) ≤
      R * total law T (ordinary g 1 a) (weight r L H) := by
  intro H
  let Z := fun b w (ω : Table) => weight r L H b w ω *
    chance loc K A δ r k₀ k (L ++ s::M) s ω b w
  have he : total law T (ordinary g 1 a) (weight r (L ++ [s]) H) =
      total law T (ordinary g 1 a) Z := by
    refine Finset.sum_congr rfl fun b _ => tsum_congr fun w => ?_
    exact congrArg (· * ordinary g 1 a b w) (update_integral hL hk₀ hk hr)
  have hz (b) (_ : b ∈ T) (w) : Measurable (Z b w) := measurable_update hL hk₀ hk hr
  have hw (b) (_ : b ∈ T) (w) : Measurable (weight r L H b w) :=
    measurable_weight fun _ _ => measurable_events ..
  rw [he,total_eq_lintegral hz,total_eq_lintegral hw,← lintegral_const_mul' _ _ hR]
  exact lintegral_mono fun ω => over_cells hL hk₀ hk hK ha (h ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
