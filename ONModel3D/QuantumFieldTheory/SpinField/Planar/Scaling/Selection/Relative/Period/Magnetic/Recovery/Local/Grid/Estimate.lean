module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The selected count is the exact integral of the unit step
function. The boundary contribution is summable on geometric grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open scoped Topology Classical symmDiff

variable {S T : Set (Point 2)} {a v C : ℝ} {x y : Point 2} {i j : Site}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def step (a : ℝ) (f : Site → E) (x : Point 2) := f (nearest (a⁻¹ • x))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem step_eq {f : Site → E} (h : x ∈ tile a i) :
    step a f x = f i := congrArg f (mem_tile.mp h)

omit [NormedSpace ℝ E] in
theorem step_integrable (ha : 0 < a) (f : Site → E) :
    IntegrableOn (step a f) (cover a S) := by
  refine integrableOn_finset_iUnion.mpr fun i _ =>
    (integrableOn_const (C := f i) ?_).congr_fun (fun _ h => (step_eq h).symm) (tile_measurable _ _)
  rw [tile_mass ha]
  exact ENNReal.ofReal_ne_top

theorem step_integral [CompleteSpace E] (ha : 0 < a) (f : Site → E) :
    (∫ x in cover a S, step a f x) = ∑ i ∈ selected a S, (a^3) • f i := by
  rw [split (step_integrable ha f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_congr_fun (tile_measurable a i)
    (show EqOn (step a f) (fun _ => f i) (tile a i) from fun _ hx => step_eq hx),
    setIntegral_const,tile_real ha]

theorem cover_finite (ha : 0 < a) : volume (cover a S) ≠ ⊤ := by
  rw [cover_mass ha]
  exact ENNReal.ofReal_ne_top

theorem count (h : Regular S) (ha : 0 < a) :
    |(selected a S).card*a^3-volume.real S| ≤ volume.real (cover a S ∆ S) := by
  have hv : volume.real (cover a S) = (selected a S).card*a^3 := by
    rw [measureReal_def,cover_mass ha,ENNReal.toReal_ofReal (by positivity)]
  rw [← hv]
  exact abs_measureReal_sub_le_measureReal_symmDiff' (cover_measurable _ _).nullMeasurableSet h.measurable.nullMeasurableSet
    (cover_finite ha) h.bounded.measure_lt_top.ne

theorem count_summable (h : Regular S) {b : ℝ} (hb : 1 < b) :
    Summable fun n : ℕ => (selected ((b^n)⁻¹) S).card*((b^n)⁻¹)^3-volume.real S := by
  have h₀ := zero_lt_one.trans hb
  exact Summable.of_norm_bounded (h.summable hb) fun _ => by
    rw [Real.norm_eq_abs]
    exact count h (by positivity)

theorem boundary (h : Regular S) (ha : 0 < a) (f : Point 2 → E)
    (ht : IntegrableOn f (cover a S)) (hs : IntegrableOn f S)
    (hb : ∀ x ∈ cover a S ∆ S, ‖f x‖ ≤ C) :
    ‖(∫ x in cover a S, f x) - ∫ x in S, f x‖ ≤ volume.real (cover a S ∆ S) * C := by
  have hm := cover_measurable a S
  have hd := hm.symmDiff h.measurable
  have he : volume (cover a S ∆ S) ≠ ⊤ :=
    ne_top_of_le_ne_top ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (cover_finite ha),
        h.bounded.measure_lt_top⟩)).ne (measure_mono symmDiff_subset_union)
  rw [← integral_indicator hm,← integral_indicator h.measurable,
    ← integral_sub (ht.integrable_indicator hm) (hs.integrable_indicator h.measurable),
    ← smul_eq_mul,← setIntegral_const,← integral_indicator hd]
  refine norm_integral_le_of_norm_le ((integrableOn_const he).integrable_indicator hd)
    (.of_forall fun x => ?_)
  by_cases hx : x ∈ cover a S <;> by_cases hy : x ∈ S <;>
    simp [hx,hy,mem_symmDiff] <;> apply hb <;> simp [hx,hy,mem_symmDiff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
