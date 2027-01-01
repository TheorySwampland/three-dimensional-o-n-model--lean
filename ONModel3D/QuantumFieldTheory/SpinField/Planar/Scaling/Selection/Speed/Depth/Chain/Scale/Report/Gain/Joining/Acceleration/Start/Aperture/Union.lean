module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Remainder

/-! The discrepancy for a finite word is dominated by a sum of its individual shell integrals, even if their images overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
local notation "ρ" => QFTInfra.Foundation.radius
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

open Selection.Letter.Period.Magnetic.Insertion (band_integrable puncture puncture_measurable)
open Selection.Letter.Period.Magnetic.Insertion.Weak (ae_radius)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Current.Multiple (norm_le_radius)

variable {f g : Vector → ℝ}

open Finset

variable {ι : Type} [Fintype ι] (p : ι → Vector) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hf : ∀ i, Negligible (p i) f)

def cover (p : ι → Vector) (d : ι → ℝ) (f : Vector → ℝ) (t : ℝ) (y : Vector) :=
  ∑ i, (mismatch (p i) (t*d i)).indicator (fun y => ‖f y‖) y

theorem scale_positive {d : ℝ} (h : 0 < d) :
    Tendsto (fun t => t*d) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [id_eq,zero_mul] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const d
  filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht h

include hd hf in
theorem cover_small :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (cover p d f t)) ∧
    Tendsto (fun t => ∫ y, cover p d f t y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi := eventually_all.mpr fun i => (scale_positive (hd i)).eventually (hf i).integrable
  let g (i : ι) (t : ℝ) := (mismatch (p i) (t*d i)).indicator (fun y => ‖f y‖)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, Integrable (g i t) :=
    hi.mono fun _ ht i => (integrable_indicator_iff (measurable_mismatch ..)).mpr (ht i).norm
  constructor
  · exact hh.mono fun _ ht => integrable_finsetSum _ fun i _ => ht i
  have he (i : ι) : Tendsto (fun t => ∫ y, g i t y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simp only [g,integral_indicator (measurable_mismatch ..)]
    exact (hf i).limit.comp (scale_positive (hd i))
  have ht := tendsto_finsetSum univ fun i _ => he i
  rw [sum_const_zero] at ht
  exact ht.congr' (hh.mono fun _ h => (integral_finsetSum _ fun i _ => h i).symm)

def hard (p : ι → Vector) (d : ι → ℝ) (t : ℝ) {E : Type} [Zero E] (f : Vector → E) (y : Vector) :=
  if ∀ i, t*d i * unit (p i) < chord (p i) y then f y else 0

local notation "flat" => Selection.Letter.Period.Magnetic.Insertion.hard

theorem cover_bound (t : ℝ) (f : Vector → ℝ) (y : Vector) :
    ‖hard p d t f y - flat p d t f y‖ ≤ cover p d f t y := by
  have hn (i : ι) : 0 ≤ (mismatch (p i) (t*d i)).indicator (fun y => ‖f y‖) y :=
    Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  by_cases he : ∃ i, y ∈ mismatch (p i) (t*d i)
  · obtain ⟨i,hi⟩ := he
    refine le_trans ?_ (single_le_sum (fun i _ => hn i) (mem_univ i))
    rw [Set.indicator_of_mem hi,hard,Selection.Letter.Period.Magnetic.Insertion.hard]
    split <;> split <;> simp
  have hh : (∀ i, t*d i < ρ (y-p i)) ↔ ∀ i, t*d i * unit (p i) < chord (p i) y :=
    forall_congr' fun i => outside_iff (fun h => he ⟨i,h⟩)
  simp only [hard,Selection.Letter.Period.Magnetic.Insertion.hard,hh,sub_self,norm_zero]
  exact sum_nonneg fun i _ => hn i

theorem hard_measurable (t : ℝ) (hf : Measurable f) :
    Measurable (hard p d t f) ∧ Measurable (flat p d t f) := by
  constructor
  · refine Measurable.ite ?_ hf measurable_const
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((Spherical.Atlas.chart_continuous _).dist continuous_const).measurable
  refine Measurable.ite ?_ hf measurable_const
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (continuous_radius.comp (continuous_id.sub continuous_const)).measurable

include hd hf in
theorem hard_small (hm : Measurable f) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (fun y => hard p d t f y - flat p d t f y)) ∧
    Tendsto (fun t => ∫ y, (hard p d t f y - flat p d t f y)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨hi,ht⟩ := cover_small p d hd hf
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (fun y => hard p d t f y - flat p d t f y) := by
    filter_upwards [hi] with t h
    obtain ⟨hi₁,hi₂⟩ := hard_measurable p d t hm
    exact h.mono' (hi₁.sub hi₂).aestronglyMeasurable (.of_forall (cover_bound p d t f))
  refine ⟨hs,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hs,hi] with t h h'
  exact (norm_integral_le_integral_norm _).trans (integral_mono h.norm h' (cover_bound p d t f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
