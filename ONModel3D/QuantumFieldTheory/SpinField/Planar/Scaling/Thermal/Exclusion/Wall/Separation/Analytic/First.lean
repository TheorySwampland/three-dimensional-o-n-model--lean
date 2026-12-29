module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Nested

/-! For the measured pair, only the first directional Ward equation
remains to be verified on the actual stress words. Spatial continuity,
first and mixed second difference bounds, and convergence of every
marked table follow from the fixed-radius first predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open Delete.Exterior.Shell (fraction fraction_pos fraction_le area area_finite measurable_region)
open Delete.Exterior.Packing (History addOne)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {U : Ultrafilter ι} {V : Ultrafilter (ℝ × ι)} {Z : Experiment ι}
    {A B C : ℝ} {p d : ℕ} {s : Marks} {t : ℝ}

def flux (Z : Experiment ι) (U : Ultrafilter ι) (s : Marks) (t : ℝ) :=
  ∫ y, addOne (table U shell Z.read) s t
    (transport (matrix Z.unit⁻¹) (test Z.unit⁻¹) s t) y ∂area

def First (Z : Experiment ι) (U : Ultrafilter ι) : Prop :=
  ∃ (V : Ultrafilter (ℝ × ι)) (b : ℝ),
    (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι) ∧ 0 < b ∧
    ∀ s, History fraction s → Within shell s → ∀ t ∈ Metric.ball (0:ℝ) b,
      Tendsto (Z.difference s t) (V : Filter (ℝ × ι)) (𝓝 (Z.flux U s t))

theorem limit_snd (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (g : ι → ℝ) :
    limUnder (V : Filter (ℝ × ι)) (fun z => g z.2) = limUnder (U : Filter ι) g := by
  change limUnder (V : Filter (ℝ × ι)) (g ∘ Prod.snd) = _
  rw [limUnder,← Filter.map_map,mesh_projection hV]
  rfl

theorem table_snd (hV : (V : Filter (ℝ × ι)) ≤ (𝓝[>] (0:ℝ)).curry (U : Filter ι))
    (Z : Experiment ι) :
    table V shell (fun s t z => Z.read s t z.2) = table U shell Z.read := by
  funext s t
  simp only [table,limit_snd hV]

theorem Fits.around (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hF : Z.First U)
    {f : ℝ → ι → ℝ} {x : ℝ} (hf : ∀ u, f (x+u) =ᶠ[(U : Filter ι)] Z.read [] u) :
    Around (Point 2) (Fin 3) (U : Filter ι) f x := by
  obtain ⟨V,b,hV,hb',he⟩ := hF
  obtain ⟨a,ha,hu,hg⟩ := travel_radius h.positive
  obtain ⟨δ,hδ,hk⟩ := smooth Z.unit⁻¹
  let r := min a b
  have hr : 0 < r := lt_min ha hb'
  have hr' : r ≤ 1 := (min_le_left ..).trans hu
  have he' (u : ℝ) (h' : u ∈ Metric.ball (0:ℝ) r) : Z.RegularTime u := by
    obtain ⟨h₁,h₂⟩ := hg u (Metric.ball_subset_ball (min_le_left ..) h')
    exact ⟨h₁,h₂ Z.origin⟩
  have hs : Tendsto (fun z : ℝ × ι => z.1⁻¹) (V : Filter (ℝ × ι)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_fst.mono_left (hV.trans curry_le_prod))
  have hv : Tendsto Prod.snd (V : Filter (ℝ × ι)) (U : Filter ι) :=
    tendsto_snd.mono_left (hV.trans curry_le_prod)
  let : IsFiniteMeasure ((volume : Measure (Point 2)).restrict shell) := area_finite
  have hZ := h.positive
  refine Around.project (V := V) (realize (μ := volume)
    (F := fun s t z => Z.read s t z.2) (W := fun z => Z.W z.2)
    (M := C/(Z.unit/100)^3) (D := max (A/(Z.unit/100)^p) (B/(Z.unit/100)^d))
    hb (by simp [Point]) measurable_region fraction_pos fraction_le hr hr'
    (by positivity) (by positivity) hδ.le hs (fun z => hw z.2) hk ?_ ?_ ?_ ?_) hV
  · exact fun u _ => hv.eventually (hf u)
  · exact fun s h₁ h₂ u h₃ =>
      hv.eventually (h.sample (distinct fraction_pos h₁) h₂ (he' u h₃))
  · intro s h₁ h₂ u h₃ j y hy hne
    simp_rw [limit_snd hV]
    exact h.entry hb hw hA hB hC (distinct fraction_pos h₁) h₂ (he' u h₃) j hy hne
  intro s h₁ h₂ u h₃
  rw [table_snd hV]
  have hh := he s h₁ h₂ u (Metric.ball_subset_ball (min_le_right ..) h₃)
  refine Walk.affine (t := u) (x := Z.centers s) (X := Z.letters s)
    hb h.grows hw (h.priced hA hB hC s) ?_ hV (axes s) (Experiment.speed s)
    (.of_forall fun z => h.speed s u z) hh
  filter_upwards [Metric.isOpen_ball.eventually_mem h₃] with z hz
  exact h.clear (distinct fraction_pos h₁) h₂ (he' z hz).1 (he' z hz).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
