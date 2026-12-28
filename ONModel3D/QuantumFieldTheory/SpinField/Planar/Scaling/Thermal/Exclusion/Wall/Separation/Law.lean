module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Charged
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Finite magnetic marginals under the original vacuum and the two
nonnegative sources. Their weak limits determine the normalization and
give an error estimate for every closed finite-dimensional test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Filter
open NonGaussian (betaChi)
open scoped ENNReal Topology

variable {Ω ι I : Type*} [MeasurableSpace Ω] {l : Filter ι} {B K k : ℕ}
  {v : Belt Ω B K} {n : ι → ℕ} {t : ℝ} {p : ι → Pair}

/-- Magnetic windows labelled by an arbitrary family. Each fixed
window is uniformly bounded in the lattice approximation. -/
structure Table (ι I : Type*) where
  colour : I → Fin 2
  window : ι → I → Site → ℝ
  bounded : ∀ j, ∃ C : ℝ, ∀ i x, |window i j x| ≤ C

def Table.read (F : Table ι I) (t : ℝ) (N : ℕ) (i : ι) (σ : SpinConfiguration 2) (j : I) :=
  ∑ x : ↥(sites t N), F.window i j x * (σ x).val (F.colour j) / unit t N

theorem Table.measurable (F : Table ι I) (t : ℝ) (N : ℕ) (i : ι) :
    Measurable (F.read t N i) := by
  refine Measurable.of_eval fun j => Continuous.measurable ?_
  unfold read
  fun_prop

def fieldMeasure (p : Pair) : FiniteMeasure (SpinConfiguration 2) :=
  ⟨vacuum.withDensity (ENNReal.ofReal ∘ p.source),
    p.original_finite measurable_id ⟨vacuum,inferInstance⟩⟩

theorem map_original (a : Frame Ω) (N : ℕ)
    (hv : (v.law N betaChi).toMeasure.map v.spin = vacuum) :
    (a.original v N).map v.spin = (fieldMeasure a.pair).toMeasure := by
  ext S hs
  change ((v.law N betaChi).toMeasure.withDensity _).map _ S =
    vacuum.withDensity (ENNReal.ofReal ∘ a.pair.source) S
  rw [Measure.map_apply v.measurable hs, withDensity_apply _ (v.measurable hs),
    withDensity_apply _ hs, ← hv]
  exact (setLIntegral_map hs a.pair.source_measurable.ennreal_ofReal v.measurable).symm

def marginal (a : Fin k → I) (μ : ProbabilityMeasure (I → ℝ)) :
    FiniteMeasure (Fin k → ℝ) :=
  ⟨μ.toMeasure.map (select a),inferInstance⟩

def Table.sample (F : Table ι I) (a : Fin k → I) (t : ℝ) (N : ℕ) (i : ι)
    (μ : FiniteMeasure (SpinConfiguration 2)) : FiniteMeasure (Fin k → ℝ) :=
  ⟨μ.toMeasure.map (select a ∘ F.read t N i),inferInstance⟩

/-- Only finite-dimensional joint laws of the original real magnetic
windows enter the criterion. The second law is left unnormalized. -/
structure Limit (l : Filter ι) (t : ℝ) (n : ι → ℕ) (p : ι → Pair) (I : Type*) where
  table : Table ι I
  plain : ProbabilityMeasure (I → ℝ)
  charged : ProbabilityMeasure (I → ℝ)
  singular : plain.toMeasure.MutuallySingular charged.toMeasure
  first : ∀ {k : ℕ} (a : Fin k → I), Tendsto
    (fun i => table.sample a t (n i) i ⟨vacuum,inferInstance⟩) l (𝓝 (marginal a plain))
  second : ∀ {k : ℕ} (a : Fin k → I), Tendsto
    (fun i => table.sample a t (n i) i (fieldMeasure (p i))) l (𝓝 (marginal a charged))

private theorem mass (a : Fin k → I) (μ : ProbabilityMeasure (I → ℝ)) :
    ((marginal a μ).mass : ℝ) = 1 := by
  change (μ.toMeasure.map (select a)).real Set.univ = 1
  exact probReal_univ

private theorem sample_mass (F : Table ι I) (a : Fin k → I) (i : ι) (N : ℕ)
    (p : Pair) : ((F.sample a t N i (fieldMeasure p)).mass : ℝ) =
      ∫ σ, p.source σ ∂vacuum := by
  change ((fieldMeasure p).toMeasure.map (select a ∘ F.read t N i)).real Set.univ = _
  rw [map_measureReal_apply ((measurable_select a).comp (F.measurable t N i)) MeasurableSet.univ,
    Set.preimage_univ, measureReal_def]
  change (vacuum.withDensity (ENNReal.ofReal ∘ p.source) Set.univ).toReal = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (.of_forall p.source_nonneg)
      p.source_measurable.aestronglyMeasurable]
  rfl

theorem Limit.normalize (h : Limit l t n p I) :
    Tendsto (fun i => ∫ σ, (p i).source σ ∂vacuum) l (𝓝 1) := by
  have ht := NNReal.tendsto_coe.mpr (h.second (Fin.elim0 : Fin 0 → I)).mass
  simpa only [mass, sample_mass] using ht

theorem small_closed {F : Table ι I} {a : Fin k → I} {μ : ProbabilityMeasure (I → ℝ)}
    {P : ι → FiniteMeasure (SpinConfiguration 2)} {S : Set (Fin k → ℝ)} {ε : ℝ}
    (h : Tendsto (fun i => F.sample a t (n i) i (P i)) l (𝓝 (marginal a μ)))
    (hs : IsClosed S) (hm : (μ.toMeasure.map (select a)).real S < ε) :
    ∀ᶠ i in l, (P i).toMeasure.real ((select a ∘ F.read t (n i) i) ⁻¹' S) < ε := by
  have hh := FiniteMeasure.limsup_measure_closed_le_of_tendsto h hs
  have hε : (marginal a μ).toMeasure S < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hm
  filter_upwards [eventually_lt_of_limsup_lt (hh.trans_lt hε)] with i hi
  rw [← map_measureReal_apply ((measurable_select a).comp (F.measurable t (n i) i)) hs.measurableSet]
  exact ENNReal.toReal_lt_of_lt_ofReal hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
