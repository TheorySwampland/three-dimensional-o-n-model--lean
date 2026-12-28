module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transfer

/-! Passage to the first mesh limit in Ir4. No comparison in this
file requires a uniform mesh threshold in the two physical radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter MeasureTheory
open scoped Topology

/-- First take the mesh limsup of the fourfold free-box prediction,
with the physical radii frozen. -/
def wallCost (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r s : ℝ) : ℝ :=
  limsup (fun i => (L i).cost G H r s) atTop

/-- The first moment estimate is on the probe itself, before prediction. -/
def Initial (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (D : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ s : ℝ, r ≤ s →
    ∀ᶠ i in atTop, (∫ σ, |(L i).probe G H r σ| ∂((L i).cube s).toMeasure) ≤ D

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {D r s : ℝ} {P : FieldLaw 2}

theorem Initial.eventually_cost (h : Initial L G H D) (hr : 1 ≤ r) (hs : r ≤ s) :
    ∀ᶠ i in atTop, (L i).cost G H r s ≤ D := by
  filter_upwards [h r hr s hs] with i hi
  exact (freePrediction_le (L i).β ((L i).radius_pos (hr.trans hs))
    ((L i).probe G H r)).trans hi

theorem Initial.wall_bound (h : Initial L G H D) : WallBound (wallCost L G H) D := by
  intro r hr s hs
  have he := h.eventually_cost hr hs
  have hn := Eventually.of_forall (f := atTop) fun i => (L i).cost_nonneg G H r s
  refine ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le he) ?_,
    limsup_le_of_le (isBoundedUnder_of_eventually_ge hn).isCoboundedUnder_le he⟩
  intro b hb
  obtain ⟨i, hi⟩ := hb.exists
  exact ((L i).cost_nonneg G H r s).trans hi

/-- Scaling is done at each fixed row before passing to its upper
limit, even for arbitrarily large positive probe multipliers. -/
theorem Initial.limsup_cost (h : Initial L G H D) (hr : 1 ≤ r) (hs : r ≤ s)
    {z : ℝ} (hz : 0 ≤ z) :
    limsup (fun i => z * (L i).cost G H r s) atTop = z * wallCost L G H r s := by
  have hm : Monotone (fun t : ℝ => z * t) := fun _ _ hxy => mul_le_mul_of_nonneg_left hxy hz
  have hn := Eventually.of_forall (f := atTop) fun i => (L i).cost_nonneg G H r s
  exact (hm.map_limsup_of_continuousAt _ (continuous_const.mul continuous_id).continuousAt
    (isBoundedUnder_of_eventually_le (h.eventually_cost hr hs))
    (isBoundedUnder_of_eventually_ge hn).isCoboundedUnder_le).symm

theorem Initial.bounded (h : Initial L G H D) (hr : 1 ≤ r) (hs : r ≤ s)
    {z : ℝ} (hz : 0 ≤ z) :
    IsBoundedUnder (· ≤ ·) atTop (fun i => z * (L i).cost G H r s) :=
  isBoundedUnder_of_eventually_le ((h.eventually_cost hr hs).mono
    fun _ hi => mul_le_mul_of_nonneg_left hi hz)

/-- Pass the separated-wall estimates to the mesh limit, keeping a
single `wallCost` for the outer covariance and the doubled free wall. -/
theorem Initial.compare (h : Initial L G H D) (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (hH : H.Inside) (hA : A.Outside) (hD : 1 ≤ D)
    (hn : Tendsto (fun i => (L i).n) atTop atTop)
    (hw : ∀ s : ℝ, 1 ≤ s → ∀ᶠ i in atTop, (L i).Separated G A s D)
    (hr : 1 ≤ r) (hs : r ≤ s) :
    covariance P G H A r s ≤ D * wallCost L G H r s ∧
      wallCost L G H r (2*s) ≤ D * wallCost L G H r s := by
  have hsep := ((hw s (hr.trans hs)).and (hn.eventually (eventually_ge_atTop 3))).mono
    fun _ hi => hi.1.compare hH hA hi.2 hr hs
  have hD₀ := zero_le_one.trans hD
  rw [← h.limsup_cost hr hs hD₀]
  have hc := tendsto_covariance hl G H A r s
  have hn' := Eventually.of_forall (f := atTop) fun i => (L i).cost_nonneg G H r (2*s)
  have hb := h.bounded hr hs hD₀
  refine ⟨?_, limsup_le_limsup (hsep.mono fun _ hi => hi.2)
    (isBoundedUnder_of_eventually_ge hn').isCoboundedUnder_le hb⟩
  rw [← hc.limsup_eq]
  exact limsup_le_limsup (hsep.mono fun _ hi => (le_abs_self _).trans hi.1)
    hc.isBoundedUnder_ge.isCoboundedUnder_le hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
