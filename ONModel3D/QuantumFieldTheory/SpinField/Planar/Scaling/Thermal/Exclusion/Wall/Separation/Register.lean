module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Offset

/-! A retained angular label is tested against fixed finite magnetic
readings of the other part. The joint limits force translation by the
prescribed charge for every representative selected in the vacuum. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}
variable [AddCommGroup Γ] {a : ι → Spin → Γ} {k : Γ}
  {V : ι → ProbabilityMeasure Spin} {M : ProbabilityMeasure (I → ℝ)}

def Registers (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (V : ι → ProbabilityMeasure Spin) (a : ι → Spin → Γ) (k : Γ)
    (M : ProbabilityMeasure (I → ℝ)) (b : (I → ℝ) → Γ) : Prop :=
  ∀ r, ∀ F : Decision I,
    Tendsto (fun i => ∫ σ in {σ | a i σ = r - k}, (F.pull g).lattice h (j i) σ
      ∂(V i).toMeasure) l (𝓝 (∫ x in {x | b x = r}, F.read x ∂M.toMeasure))

private theorem joint_error {μ : Measure Spin} [IsProbabilityMeasure μ] {E T : Set Spin}
    (he : MeasurableSet E) (ht : MeasurableSet T) {X : Reading} (hx : Valid X) :
    |μ.real (E ∩ T) - ∫ σ in T, X σ ∂μ| ≤ loss μ (E.indicator 1) X := by
  have hv : Valid (T.indicator 1) := (show Valid (1 : Reading) from
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask ht
  have hh := event_error he (hx.int μ) (hv.int μ) hv.2
  have h₁ : (∫ σ in E, T.indicator (1 : Reading) σ ∂μ) = μ.real (E ∩ T) := by
    rw [integral_indicator_one ht,measureReal_restrict_apply ht,Set.inter_comm]
  have h₂ : (∫ σ, X σ * T.indicator (1 : Reading) σ ∂μ) = ∫ σ in T, X σ ∂μ := by
    rw [← integral_indicator ht]
    exact integral_congr_ae (.of_forall fun σ => by
      by_cases hs : σ ∈ T <;> simp [hs])
  rw [h₁,h₂] at hh
  exact hh

theorem Registers.sector (hv : Registers h l j g V a k M b)
    (ha : ∀ i, Measurable (a i)) (ht : Table h l j g L b)
    (hl : ∀ i, DependsOn (L i) (D i)) (hs : Supported h l j D g)
    (hu : Dominates l D (fun _ => vacuum) (fun i => (V i).toMeasure))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    Sector l (fun i => (V i).toMeasure) (offset L a) k := by
  refine Sector.of_offset ht.observed ha (M.map b) fun r => ?_
  rw [ProbabilityMeasure.toMeasure_map,map_measureReal_apply ht.measurable
    (measurableSet_singleton r)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,h₁⟩ := hu _ hp
  have he : MeasurableSet {x | b x = r} := ht.measurable (measurableSet_singleton r)
  obtain ⟨F,hF,hF'⟩ := event_both (record g Q) M.toMeasure he (lt_min hδ hp)
  have h₂ := (ht.cost hν hS hj r F).eventually_lt_const (hF.trans_le (min_le_left ..))
  have h₃ := Metric.tendsto_nhds.mp (hv r F) _ hp
  have h₄ := (event_shortfall M.toMeasure F _).trans_lt (hF'.trans_le (min_le_right ..))
  filter_upwards [h₁,h₂,h₃,hs.decision F] with i hi hi' hr hd
  have hx := lattice_valid h hS (F.pull g) (j i)
  have hh := hi _ ((ht.valid r i).gap hx) (gap_on (Table.on_patch hl r i) hd) hi'
  have h₅ := (joint_error (μ := (V i).toMeasure) (ht.observed i (measurableSet_singleton r))
    (ha i (measurableSet_singleton (r - k))) hx).trans_lt hh
  rw [Real.dist_eq] at hr ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₅
    ((abs_sub_le _ _ _).trans_lt (add_lt_add hr h₄))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
