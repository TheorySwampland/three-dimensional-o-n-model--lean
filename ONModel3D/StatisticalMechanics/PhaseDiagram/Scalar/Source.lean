module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.CylinderSource
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Correlation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.ErgodicSpace

/-! The two-color measures on the whole lattice, scalar-phase/README.md
(5), (15) and (16). The denominator is the sourceless partition
function even for nonempty sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

variable {β : ℝ}

theorem exists_source (b : Colour) (hb : 0 < β) (x y : Site) :
    ∃ μ : Measure Line, IsFiniteMeasure μ ∧
      ∀ (S : Finset LatticeBond) (a : ↥S → Digit),
        μ.real (cylinder S a) = readings (state b β) (pair x y * table β S a) := by
  have h := exists_cylinder_source (state b β).toMeasure (factor β) (pair x y)
    (factor_sum β) (fun S a => by
      simpa only [readings,ContinuousMap.mul_apply,table_apply] using
        pair_table_nonneg b hb x y S a)
  simpa only [readings,ContinuousMap.mul_apply,table_apply,cylinder] using h

def source (b : Colour) (hb : 0 < β) (x y : Site) : Measure Line :=
  (exists_source b hb x y).choose

instance sourceFinite (b : Colour) (hb : 0 < β) (x y : Site) :
    IsFiniteMeasure (source b hb x y) := (exists_source b hb x y).choose_spec.1

theorem source_cylinder (b : Colour) (hb : 0 < β) (x y : Site)
    (S : Finset LatticeBond) (a : ↥S → Digit) :
    (source b hb x y).real (cylinder S a) =
      readings (state b β) (pair x y * table β S a) :=
  (exists_source b hb x y).choose_spec.2 S a

theorem source_mass (b : Colour) (hb : 0 < β) (x y : Site) :
    (source b hb x y).real Set.univ = readings (state b β) (pair x y) := by
  simpa [table,cylinder] using source_cylinder b hb x y ∅ (fun _ => 0)

theorem source_le_one (b : Colour) (hb : 0 < β) (x y : Site) (s : Set Line) :
    (source b hb x y).real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans
    ((source_mass b hb x y).trans_le ((le_abs_self _).trans (abs_readings_pair _ _ _)))

abbrev current (b : Colour) (hb : 0 < β) : Measure Line := source b hb 0 0

instance currentProbability (b : Colour) (hb : 0 < β) : IsProbabilityMeasure (current b hb) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
  rw [← measureReal_def,source_mass,pair_self]
  simp [readings]

theorem current_cylinder (b : Colour) (hb : 0 < β) (S : Finset LatticeBond) (a : ↥S → Digit) :
    (current b hb).real (cylinder S a) = readings (state b β) (table β S a) := by
  rw [current,source_cylinder,pair_self,one_mul]

def joint (hb : 0 < β) (x y : Site) : Measure Net :=
  (source true hb x y).prod (source false hb x y)

instance jointFinite (hb : 0 < β) (x y : Site) : IsFiniteMeasure (joint hb x y) := by
  unfold joint
  infer_instance

abbrev law (hb : 0 < β) : Measure Net := joint hb 0 0

instance lawProbability (hb : 0 < β) : IsProbabilityMeasure (law hb) :=
  inferInstanceAs (IsProbabilityMeasure ((current true hb).prod (current false hb)))

private theorem finite_sfinite {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : SFinite μ := by infer_instance

instance sourceSFinite (b : Colour) (hb : 0 < β) (x y : Site) :
    SFinite (source b hb x y) := finite_sfinite _

theorem joint_rect (hb : 0 < β) (x y : Site) (A B : Set Line) :
    (joint hb x y).real (A ×ˢ B) =
      (source true hb x y).real A * (source false hb x y).real B := by
  rw [joint,measureReal_def,Measure.prod_prod A B,ENNReal.toReal_mul]
  rfl

theorem joint_mass (hb : 0 < β) (x y : Site) :
    (joint hb x y).real Set.univ =
      readings (plus β) (pair x y) * readings (free β) (pair x y) := by
  rw [← Set.univ_prod_univ,joint_rect,source_mass,source_mass]
  rfl

theorem joint_le_one (hb : 0 < β) (x y : Site) (s : Set Net) : (joint hb x y).real s ≤ 1 := by
  refine (measureReal_mono (Set.subset_univ s)).trans ?_
  rw [← Set.univ_prod_univ,joint_rect]
  exact (mul_le_of_le_one_right measureReal_nonneg (source_le_one _ _ _ _ _)).trans
    (source_le_one _ _ _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
