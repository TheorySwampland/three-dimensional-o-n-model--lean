module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Law

/-! The finite decision rule gives genuine lattice detectors with fixed
size and a uniform positive mass scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Filter
open NonGaussian (betaChi)

variable {Ω ι I : Type*} [MeasurableSpace Ω] {l : Filter ι} {B K k : ℕ}
  {v : Belt Ω B K} {n : ι → ℕ} {t ε : ℝ} {f : ι → Frame Ω}

namespace Table

variable (F : Table ι I) (a : Fin k → I) (D : Rule k) {C : ℝ}

theorem uniform : ∃ C > (0 : ℝ), ∀ i j x, |F.window i (a j) x| ≤ C := by
  choose M hM using F.bounded
  obtain ⟨c,hc⟩ := (Set.finite_range (M ∘ a)).bddAbove
  exact ⟨max 1 c,zero_lt_one.trans_le (le_max_left ..), fun i j x =>
    (hM _ i x).trans ((hc (Set.mem_range_self j)).trans (le_max_right ..))⟩

def detector (hc : 0 < C) (hb : ∀ i j x, |F.window i (a j) x| ≤ C)
    (i : ι) : Detector where
  count := k
  colour := F.colour ∘ a
  window := F.window i ∘ a
  score := D.score
  C := C
  L := D.L
  bound_pos := hc
  lip_pos := D.pos
  bound := hb i
  lip := D.lip

variable {a F D}

theorem detector_read {hc : 0 < C} {hb : ∀ i j x, |F.window i (a j) x| ≤ C}
    (i : ι) (t : ℝ) (N : ℕ) (σ : SpinConfiguration 2) :
    (F.detector a D hc hb i).read t N σ = D.score (select a (F.read t N i σ)) := rfl

end Table

/-- One finite rule at the prescribed accuracy gives a strictly positive
lower mass threshold independent of the lattice. -/
theorem Limit.detector (h : Limit l t n (fun i => (f i).pair) I)
    (hv : ∀ᶠ i in l, (v.law (n i) betaChi).toMeasure.map v.spin = vacuum)
    (hε : 0 < ε) (he : ε < 1) :
    ∃ b > (0 : ℝ), ∃ D : ι → Detector,
      (∀ i, 6 * (D i).L * (D i).C * b ≤ 1) ∧
      (∀ᶠ i in l, ((f i).original v (n i)).real ((D i).low v.spin t (n i)) < ε) ∧
      ∀ᶠ i in l, vacuum.real ((D i).high t (n i)) < ε := by
  obtain ⟨k,a,G,hhigh,hlow⟩ := cylinder_rule h.singular hε he
  obtain ⟨C,hC,hb⟩ := h.table.uniform a
  let D := h.table.detector a G hC hb
  have hL := G.pos
  have hpos : 0 < 6 * G.L * C := by positivity
  refine ⟨_,inv_pos.mpr hpos,D,fun _ => (mul_inv_cancel₀ hpos.ne').le,?_,?_⟩
  · have hl := small_closed (P := fun i => fieldMeasure (f i).pair)
      (h.second a) G.closed_low hlow
    filter_upwards [hl,hv] with i hi hm
    let S := (select a ∘ h.table.read t (n i) i) ⁻¹' G.low
    have hs : MeasurableSet S := G.closed_low.measurableSet.preimage
      ((measurable_select a).comp (h.table.measurable ..))
    have hs' : ((f i).original v (n i)).real (v.spin ⁻¹' S) < ε := by
      rw [← map_measureReal_apply v.measurable hs, map_original (f i) _ hm]
      exact hi
    have : IsFiniteMeasure ((f i).original v (n i)) := (f i).pair.original_finite v.measurable _
    refine (measureReal_mono ?_).trans_lt hs'
    exact fun ω hx => (show (D i).read t (n i) (v.spin ω) < 2 / 3 from hx).le
  · have hh := small_closed (P := fun _ => ⟨vacuum,inferInstance⟩)
      (h.first a) G.closed_high hhigh
    filter_upwards [hh] with i hi
    refine (measureReal_mono ?_).trans_lt hi
    exact fun σ hx => (show 1 / 3 < (D i).read t (n i) σ from hx).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
