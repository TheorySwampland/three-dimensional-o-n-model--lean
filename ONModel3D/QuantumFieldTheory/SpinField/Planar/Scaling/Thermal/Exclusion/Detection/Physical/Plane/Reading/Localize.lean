module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Sample

/-! If the magnetic limit is visible in a specified open set,
one fixed decision there approximates the original observations
in mean along the entire filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window Decision Annulus)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Block.Joint (unit_memLp)
open Recovery.Smooth
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)} {hK : IsCompact K} {s t : ℝ}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {D : ι → Set Site} {X : ι → Reading} {y : Field 2 → ℝ}
    {F : Field 2 →ᵇ ℝ}

theorem Reads.approx (he : Reads ρ π G l j X y) (r : Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ i, Valid (X i)) (hy : Measurable y) (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1)
    (hs : Seen Q V y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Decision (Exterior.Window V), ∀ᶠ i in l,
      loss vacuum (X i) (Wall.Separation.Patch.outside h f (j i)) < δ := by
  obtain ⟨f,hf⟩ := hs.score hy hb (show 0 < δ/3 by positivity)
  let T := exteriorTest f
  let Z := fun i => Wall.Separation.Patch.outside h f (j i)
  have hz i : Valid (Z i) := outside_valid h hS f _
  have hp (i) := (r.mesh (j i)).measurable
  have hF i := unit_memLp (τ := ρ) ((hx i).1.comp (hp i)) (fun _ => (hx i).2 _)
  have hY := unit_memLp (τ := ρ) (hy.comp r.field.measurable) (fun _ => hb _)
  have hZ i := unit_memLp (τ := ρ) ((hz i).1.comp (hp i)) (fun _ => (hz i).2 _)
  have hT := unit_memLp (τ := ρ) (T.continuous.measurable.comp r.field.measurable)
    (fun _ => f.bound _)
  have ha := mean_limit hF hY he
  have ht := mean_limit hZ hT (score_reads r hν hS hj T)
  rw [← r.field.map_eq,integral_map (f := fun ω => |y ω - exteriorTest f ω|)
    r.field.measurable.aemeasurable (hy.sub T.continuous.measurable).abs.aestronglyMeasurable] at hf
  refine ⟨f,?_⟩
  filter_upwards [ha.eventually_lt_const (by positivity : 0 < δ/3),
    ht.eventually_lt_const (by positivity : 0 < δ/3)] with i hi hi'
  have hv : ρ.map (π (j i)) = vacuum := (r.mesh _).map_eq.trans
    (congrArg ProbabilityMeasure.toMeasure
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi))
  have ho := (hF i).integrable one_le_two
  have hy' := hY.integrable one_le_two
  have hw := (hZ i).integrable one_le_two
  have hu := hT.integrable one_le_two
  rw [loss,← hv,integral_map (f := fun σ => |X i σ - Wall.Separation.Patch.outside h f (j i) σ|)
    (hp i).aemeasurable ((hx i).1.sub (hz i).1).abs.aestronglyMeasurable]
  have hi₁ := (ho.sub hy').abs
  have hi₂ := (hy'.sub hu).abs
  have hi₃ := (hw.sub hu).abs
  refine lt_of_le_of_lt (integral_mono (ho.sub hw).abs (hi₁.add (hi₂.add hi₃)) fun ξ => ?_) ?_
  · exact (abs_sub_le _ (y (G ξ)) _).trans (add_le_add le_rfl
      ((abs_sub_le _ (T (G ξ)) _).trans_eq (congrArg (_ + ·) (abs_sub_comm ..))))
  rw [integral_add' hi₁ (hi₂.add hi₃),integral_add' hi₂ hi₃]
  exact (add_lt_add hi (add_lt_add hf hi')).trans_eq (by ring)

theorem Reads.strong (he : Reads ρ π G l j X y) (r : Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ i, Valid (X i)) (hy : Measurable y) (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1)
    (hs : Seen Q V y) (hv : ∀ x ∈ V, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hd : ∀ᶠ i in l, table h V (j i) ⊆ D i) : Strong h l j t D X := by
  intro δ hδ
  obtain ⟨F,hF⟩ := he.approx r hν hS hj hx hy hb hs hδ
  have hu : Supported h l j D (windows hv) := windows_supported hS hv hd
  exact ⟨F.pull (windows hv),(hu.decision F).and hF⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
