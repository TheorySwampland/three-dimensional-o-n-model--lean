module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Lattice

/-! Fixed-order preparation from the three individual bond readings.
For every separated configuration the entire inserted corrected kernel
is small. Compactness is used only for the finitely many subword moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open Stress.Fixed (prediction)
open NonGaussian (betaChi)
open scoped Topology

variable {Ω ι : Type*} {f : ι → Frame Ω} {l : Filter ι} {T : ℕ → ℝ} {n : ι → ℕ}
  {B K J k : ℕ} {C M M₀ δ τ : ℝ}

private theorem inserted_small
    (hc : Pin C) (hC : 0 < C) (hM : max M₀ 1 ≤ M)
    (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hp : ∀ᶠ i in l, prediction (f i).pair.X (front B K (n i)) ≤ M₀)
    (hs : Tendsto (fun i => ∫ σ, (f i).pair.X σ ∂vacuum) l (𝓝 0))
    (hw : 0 < width B K δ)
    (hr : ∀ᶠ i in l, 0 < ⌊width B K δ * (n i : ℝ)⌋₊)
    (hb : ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∃ D ≥ (0 : ℝ), ∀ᶠ i in l, ∀ j, ∃ G,
      Change (bond T (n i) j) G ⌊width B K δ * (n i : ℝ)⌋₊ M η D)
    (hτ : 0 < τ) (S : Finset (Fin k)) :
    ∀ᶠ i in l, ∀ x : Fin k → LatticeBond, (∀ j, x j ∈ bonds B K (n i)) →
      ¬near δ (n i) x → |raw T (n i) x (f i).pair.X S| ≤ τ := by
  let A := (S.card : ℝ) * price C M S.card
  have hm := (le_max_right _ _).trans hM
  have hA : 0 ≤ A := by unfold A price; positivity
  let η := min 1 (τ / 2 / (1 + A))
  have hη : η ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left ..⟩
  have he : A * η ≤ τ / 2 := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hη.1.le).trans ?_
    exact (le_div_iff₀ (by positivity : 0 < 1 + A)).mp (min_le_right _ _)
  obtain ⟨D,_,hd⟩ := hb η hη
  have ht := hs.mul_const (D ^ S.card)
  rw [zero_mul] at ht
  filter_upwards [hg, hp, hr, hd, ht.eventually_le_const (half_pos hτ)]
    with i hi hu hi' hD hsmall x hx ha
  have ha' := cubes hi hi' (Nat.floor_le (by positivity)) hx ha
  refine (inserted_bound hc hC hi hx ha' (hu.trans ((le_max_left _ _).trans hM)) hD S).trans ?_
  exact (add_le_add hsmall he).trans_eq (add_halves τ)

/-- One approximation at the origin, transported to each bond. The
bound for the near source needs no rate of decay. -/
theorem One.separated (h : One l T n) (hB : 8 < B) (hK : 256 ≤ K)
    (hn : Tendsto n l atTop) (ht : Current.BoundedTwist)
    (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hp : ∀ᶠ i in l, prediction (f i).pair.X (front B K (n i)) ≤ M₀)
    (hs : Tendsto (fun i => ∫ σ, (f i).pair.X σ ∂vacuum) l (𝓝 0))
    (J k : ℕ) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, Separated (f i).pair B K T (n i) J k δ 0 ε := by
  have hw := width_pos hB hK hδ
  obtain ⟨C,hC,hc⟩ := pin ht
  obtain ⟨M,hM,hb⟩ := h.bounds hn hw M₀
  have hm := (le_max_right _ _).trans hM
  obtain ⟨τ,hτ,hsmall⟩ := small k J (vacuumCost_nonneg k hC hm) hε
  have hr : ∀ᶠ i in l, 0 < ⌊width B K δ * (n i : ℝ)⌋₊ :=
    ((tendsto_nat_floor_mul_atTop _ hw).comp hn).eventually (eventually_gt_atTop 0)
  obtain ⟨D,_,hv⟩ := hb 1 ⟨zero_lt_one,le_rfl⟩
  have hu := eventually_all.mpr (fun S : Finset (Fin k) =>
    inserted_small hc hC hM hg hp hs hw hr hb hτ S)
  filter_upwards [hg, hr, hv, hu] with i hi hi' hF hu' x hx ha
  refine Pair.prepared_zero _ le_rfl ?_
  rw [corrected_eq]
  refine hsmall _ _ ?_ (fun S => hu' S x hx ha)
  have ha' := cubes hi hi' (Nat.floor_le (by positivity)) hx ha
  exact vacuum_bound hc hC hm hi.fits hx ha' (fun j => (hF j).choose_spec.before)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction
