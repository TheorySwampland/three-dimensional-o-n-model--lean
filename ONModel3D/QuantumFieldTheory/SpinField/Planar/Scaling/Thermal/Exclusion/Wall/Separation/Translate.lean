module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Kernel

/-! The translation of the continuum magnetic labels identifies the
level of the old label under each actual positive preparation. Only
uniform absolute continuity on the retained table is needed here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}
variable {G : ι → Set Site} {μ : ι → Measure Spin} {k : Γ}
  {M : ProbabilityMeasure ((I → ℝ) × (I → ℝ))}

theorem prediction_contract {X Y : Reading} {A : Set Site}
    (hx : Valid X) (hy : Valid Y) (hd : DependsOn X A) :
    loss vacuum X (predictOld A Y) ≤ loss vacuum X Y := by
  have hu (Z : Reading) : DependsOn Z Set.univ :=
    fun _ _ he => congrArg Z (funext fun x => he x trivial)
  exact (redraw_loss hx hy hd (hu Y) Set.inter_subset_right).trans_eq
    (redrawn Set.inter_subset_right (hx.gap hy) (hu _))

omit [Countable Γ] in
private theorem shifted_integral (hb : Measurable b)
    (he : ∀ᵐ z ∂M.toMeasure, b z.1 - b z.2 = k) (r : Γ) (F : Decision I) :
    (∫ x in {x | b x = r}, F.read x ∂(M.map Prod.fst).toMeasure) =
      ∫ z in {z | b z.2 = r - k}, F.read z.1 ∂M.toMeasure := by
  have h₁ : MeasurableSet {x | b x = r} := hb (measurableSet_singleton r)
  have h₂ : MeasurableSet {z : (I → ℝ) × (I → ℝ) | b z.2 = r - k} :=
    (hb.comp measurable_snd) (measurableSet_singleton _)
  rw [← integral_indicator h₁,ProbabilityMeasure.toMeasure_map,integral_map
    measurable_fst.aemeasurable (F.measurable.indicator h₁).aestronglyMeasurable,
    ← integral_indicator h₂]
  refine integral_congr_ae ?_
  filter_upwards [he] with z hz
  have h₃ : b z.2 = r - k ↔ b z.1 = r := by
    have h₄ : b z.1 - k = b z.2 := by rw [← hz,sub_sub_cancel]
    exact h₄ ▸ sub_left_inj
  simp only [Set.indicator,Set.mem_ofPred_eq,h₃]

omit [Countable Γ] in
private theorem shifted_error (hb : Measurable b)
    (he : ∀ᵐ z ∂M.toMeasure, b z.1 - b z.2 = k) (r : Γ) (F Z : Decision I) :
    |(∫ x in {x | b x = r}, F.read x ∂(M.map Prod.fst).toMeasure) -
      ∫ z, F.read z.1 * Z.read z.2 ∂M.toMeasure| ≤
      chargeCost (M.map Prod.snd).toMeasure b (r - k) Z := by
  have h₁ : MeasurableSet {x | b x = r - k} := hb (measurableSet_singleton (r-k))
  have h₂ : MeasurableSet {z : (I → ℝ) × (I → ℝ) | b z.2 = r - k} :=
    (hb.comp measurable_snd) (measurableSet_singleton _)
  rw [shifted_integral hb he,chargeCost,map_distance M Z measurable_snd h₁]
  simp_rw [mul_comm (F.read _)]
  exact event_error h₂
    (bounded_integrable M.toMeasure (Z.measurable.comp measurable_snd) (fun z => Z.bound z.2))
    (bounded_integrable M.toMeasure (F.measurable.comp measurable_fst) (fun z => F.bound z.1))
    (fun z => F.bound z.1)

omit [Countable Γ] in
theorem Couples.registers {V : ι → ProbabilityMeasure Spin}
    (hc : Couples h l j g G (fun i => (V i).toMeasure) M)
    (he : ∀ᵐ z ∂M.toMeasure, b z.1 - b z.2 = k)
    (ht : Table h l j g L b) (hd : ∀ i, DependsOn (L i) (G i))
    (hu : Dominates l G (fun _ => vacuum) (fun i => (V i).toMeasure))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    Registers h l j g V L k (M.map Prod.fst) b := by
  intro r F
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,h₁⟩ := hu _ hp
  have hm : MeasurableSet {x | b x = r - k} := ht.measurable (measurableSet_singleton _)
  obtain ⟨Z,hZ,hZ'⟩ := event_both (record g Q) (M.map Prod.snd).toMeasure hm (lt_min hδ hp)
  have h₂ := (ht.cost hν hS hj _ Z).eventually_lt_const (hZ.trans_le (min_le_left ..))
  have h₃ := Metric.tendsto_nhds.mp (hc F Z) _ hp
  have h₄ := (shifted_error ht.measurable he r F Z).trans_lt (hZ'.trans_le (min_le_right ..))
  filter_upwards [h₁,h₂,h₃] with i hi hi' hq
  have hx := lattice_valid h hS (F.pull g) (j i)
  have hy := lattice_valid h hS (Z.pull g) (j i)
  have hv := predictOld_valid (G i) hy
  have hw := ht.valid (r-k) i
  have hs := Table.on_patch hd (r-k) i
  have h₅ := hi _ (hw.gap hv) (gap_on hs (predictOld_on ..))
    ((prediction_contract hw hy hs).trans_lt hi')
  have h₆ := (event_error (ht.observed i (measurableSet_singleton (r-k)))
    (hv.int (V i).toMeasure) (hx.int _) hx.2).trans_lt h₅
  simp_rw [mul_comm (predictOld _ _ _)] at h₆
  rw [Real.dist_eq] at hq ⊢
  rw [abs_sub_comm] at h₄
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₆
    ((abs_sub_le _ _ _).trans_lt (add_lt_add hq h₄))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
