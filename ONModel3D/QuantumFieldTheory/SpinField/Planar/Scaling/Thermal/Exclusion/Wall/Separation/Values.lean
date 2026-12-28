module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Weighted

/-! Against a moving bounded angular test, the limiting weighted
mass of a magnetic event is independent of the angular lift. The
masses are finitely additive and dominated by the magnetic law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {w : I → Annulus t} {E F : Set (I → ℝ)}
  {A B : ι → Set Spin} {X : ι → Reading} {U : Ultrafilter ι}

theorem Lift.same_limit {m : ℝ} (he : Lift h l j w E A) (hf : Lift h l j w E B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ i, Valid (X i))
    (ht : Tendsto (fun i => ∫ σ in A i, X i σ ∂vacuum) l (𝓝 m)) :
    Tendsto (fun i => ∫ σ in B i, X i σ ∂vacuum) l (𝓝 m) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/3 := by positivity
  obtain ⟨G,hg⟩ := Decision.event (μ := record w Q) he.measurable hd
  filter_upwards [(he.cost hν hS hj G).eventually_lt_const hg,
    (hf.cost hν hS hj G).eventually_lt_const hg,(Metric.tendsto_nhds.mp ht _ hd)]
    with i ha hb hh
  rw [Real.dist_eq] at hh ⊢
  have hu : Valid (1:Reading) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have hv := hu.mask (he.angular i)
  have hw := hu.mask (hf.angular i)
  have hy := lattice_valid h hS (G.pull w) (j i)
  have hu' := test_loss (hw.int vacuum) (hv.int vacuum) (hx i)
  simp only [← Set.indicator_mul_left,Pi.one_apply,one_mul,integral_indicator (he.angular i),
    integral_indicator (hf.angular i)] at hu'
  rw [loss_symm vacuum ((A i).indicator 1)] at ha
  refine (abs_sub_le ..).trans_lt ((add_lt_add (hu'.trans_lt
    ((triangle hw hy hv).trans_lt (add_lt_add hb ha))) hh).trans_eq (by ring))

def Values (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (w : I → Annulus t)
    (X : ι → Reading) (v : Set (I → ℝ) → ℝ) : Prop :=
  ∀ E, (v E ∈ Set.Icc 0 ((record w Q).real E)) ∧ ∀ A, Lift h l j w E A →
    Tendsto (fun i => ∫ σ in A i, X i σ ∂vacuum) l (𝓝 (v E))

theorem values_exist (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j (U : Filter ι) atTop)
    (w : I → Annulus t) (hx : ∀ i, Valid (X i)) :
    ∃ v, Values h (U : Filter ι) j w X v := by
  suffices hv : ∀ E, ∃ r ∈ Set.Icc 0 ((record w Q).real E), ∀ A,
      Lift h (U : Filter ι) j w E A →
        Tendsto (fun i => ∫ σ in A i, X i σ ∂vacuum) (U : Filter ι) (𝓝 r) from
    Classical.skolem.mp hv
  intro E
  by_cases he : MeasurableSet E
  · obtain ⟨A,_,ha,_,_⟩ := Lift.pair h hν hS hj he MeasurableSet.empty
      (Set.disjoint_empty _) w
    let m := fun i => ∫ σ in A i, X i σ ∂vacuum
    have hb (i) : m i ≤ vacuum.real (A i) := by
      simpa only [setIntegral_const,smul_eq_mul,mul_one] using
        integral_mono ((hx i).int (vacuum.restrict (A i))) (integrable_const (1:ℝ))
          (fun σ => ((hx i).2 σ).2)
    have ht' : ∀ᶠ i in (U : Filter ι), m i ∈ Set.Icc (0:ℝ) 1 :=
      .of_forall fun i => ⟨integral_nonneg fun σ => ((hx i).2 σ).1,
        (hb i).trans ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
    have hm : Set.Icc (0:ℝ) 1 ∈ U.map m := Ultrafilter.mem_map.mpr ht'
    obtain ⟨r,hr,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
    have hl : Tendsto m (U : Filter ι) (𝓝 r) := ht
    exact ⟨r,⟨hr.1,le_of_tendsto_of_tendsto hl ha.marginal (.of_forall hb)⟩,
      fun _ hf => ha.same_limit hf hν hS hj hx hl⟩
  exact ⟨0,⟨le_rfl,measureReal_nonneg⟩,fun _ hf => False.elim (he hf.measurable)⟩

theorem Values.add [l.NeBot] {v : Set (I → ℝ) → ℝ} (hv : Values h l j w X v)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ i, Valid (X i)) (he : MeasurableSet E) (hf : MeasurableSet F)
    (hd : Disjoint E F) : v (E ∪ F) = v E + v F := by
  obtain ⟨A,B,ha,hb,hs⟩ := Lift.pair h hν hS hj he hf hd w
  refine tendsto_nhds_unique ((hv _).2 _ (ha.union hb hS hd hs))
    ((((hv _).2 _ ha).add ((hv _).2 _ hb)).congr fun i => ?_)
  exact (setIntegral_union (hs i) (hb.angular i)
    ((hx i).int vacuum).integrableOn ((hx i).int vacuum).integrableOn).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
