module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.AtlasWeights

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeightedScore

/-! The projected report pairs with every bounded continuous
observable of the original field. No restriction to a bounded
region is made on either the test or the angular report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {α : Type} [Fintype α] {Z : α → ι → Reading} {M : α → FiniteMeasure Atlas}
  {y : Field 2 → ℝ}

def ProjectsField (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (X : ι → Reading) (y : Field 2 → ℝ) : Prop :=
  Measurable y ∧ (∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) ∧ ∀ F : Field 2 →ᵇ ℝ,
    Tendsto (fun i => ∫ σ, F (Window.normalized h (j i) σ) * X i σ ∂vacuum) l
      (𝓝 (∫ ω, F ω * y ω ∂Q.toMeasure))

private def gap (F G : Field 2 →ᵇ ℝ) : Field 2 →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun ω => |F ω - G ω|) (F.continuous.sub G.continuous).abs
    (‖F‖+‖G‖) fun ω => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub ..).trans (add_le_add (F.norm_coe_le_norm ω) (G.norm_coe_le_norm ω))

theorem ProjectsField.of_chart (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (hx : ∀ i, Valid (X i))
    (hy : Measurable y) (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ G : Atlas →ᵇ ℝ, Tendsto
      (fun i => ∫ σ, X i σ * G (chart (Window.normalized h (j i) σ)) ∂vacuum)
      l (𝓝 (∫ ω, y ω * G (chart ω) ∂Q.toMeasure))) :
    ProjectsField h l j X y := by
  refine ⟨hy,hb,fun F => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hd : 0 < ε/3 := by positivity
  obtain ⟨G,hG⟩ := chart_density Q F hd
  let H := G.compContinuous ⟨_,chart_continuous⟩
  have hu := (whole_limit h hν hS hj (gap F H)).eventually_lt_const hG
  have hw := (weighted_error (F.integrable Q.toMeasure) (H.integrable _) hy hb).trans_lt hG
  rw [abs_sub_comm] at hw
  have he : Tendsto (fun i => ∫ σ, H (Window.normalized h (j i) σ) * X i σ ∂vacuum) l
      (𝓝 (∫ ω, H ω * y ω ∂Q.toMeasure)) := by
    simp_rw [mul_comm (H _)]
    exact ht G
  filter_upwards [hu,Metric.tendsto_nhds.mp he _ hd] with i hi hi'
  have hi₁ (G : Field 2 →ᵇ ℝ) :
      Integrable (fun σ => G (Window.normalized h (j i) σ)) vacuum :=
    (G.continuous.comp ((lattice_scaled hS (probeUnit ν S p)).continuous _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hh := (test_loss (hi₁ F) (hi₁ H) (hx i)).trans_lt hi
  rw [Real.dist_eq] at hi' ⊢
  exact (abs_sub_le ..).trans_lt ((add_lt_add hh
    ((abs_sub_le ..).trans_lt (add_lt_add hi' hw))).trans_eq (by ring))

theorem project_whole (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j (U : Filter ι) atTop)
    (hx : ∀ a i, Valid (Z a i)) (hz : ∀ i σ, ∑ a, Z a i σ = 1) :
    ∃ y : α → Field 2 → ℝ, Allocation y ∧ ∀ a, ProjectsField h (U : Filter ι) j (Z a) (y a) := by
  obtain ⟨M,hm,hp⟩ := collect h hν hS hj hx hz
  obtain ⟨Y,hy,hg⟩ := atlas_weights hm
  let y := fun a => Y a ∘ chart
  have he : Allocation y :=
    ⟨fun a => (hy.1 a).comp chart_continuous.measurable,
      fun _ _ => hy.2.1 _ _,fun _ => hy.2.2 _⟩
  refine ⟨y,he,fun a => ProjectsField.of_chart hν hS hj (hx a) (he.1 a) (he.2.1 a)
    (fun G => ?_)⟩
  have hl := hp a G
  rw [hg] at hl
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
