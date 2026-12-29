module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization

/-! One physical magnetic table, read in the normalized spin unit. Each
term keeps its own arity and its actual compact magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Stress.Geometry (interaction_radius radius_smul)

def gain (Q : FieldLaw 2) := (Real.sqrt (line Q 1))⁻¹

def row (Q : FieldLaw 2) (A : Table ι) : Row where
  index := Σ i, Fin (A.term i).n
  color := fun e => (A.term e.1).l e.2
  test := fun e => (A.term e.1).f e.2
  rule z := ∑ i, A.coeff i * ∏ j, gain Q * z ⟨i,j⟩
  continuous := continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_apply _))

theorem read (Q : FieldLaw 2) (A : Table ι) (ω : Field 2) :
    (row Q A).apply ω = A.value (gain Q • ω) := rfl

theorem inside (Q : FieldLaw 2) (hA : A.valid) : (row Q A).inside := by
  rintro ⟨i,j⟩
  refine ⟨(hA i).good j, fun x hx => ?_⟩
  rw [interaction_radius]
  exact ((hA i).inside j x hx).2

theorem square (hw : WardMoments (normalizedLaw Q)) (A : Table ι) : (row Q A).square Q := by
  have hi := Table.square_integrable hw A
  rw [normalizedLaw,ProbabilityMeasure.toMeasure_map,integrable_map_measure] at hi
  · exact hi
  · exact (Table.square_integrable hw A).aestronglyMeasurable
  exact (continuous_const_smul _).aemeasurable

theorem inverted (Q : FieldLaw 2) (A : Table ι) (Δ : ℝ) :
    (row Q A).invert Δ = row Q (A.invert Δ) := rfl

theorem shifted (Q : FieldLaw 2) (A : Table ι) (Δ : ℝ) (s : Spacing) :
    (row Q A).shrink Δ s = row Q (A.place Δ s 0) := rfl

omit [Fintype ι] in
theorem scale_valid (hA : A.valid) (Δ : ℝ) (hs : s.val ≤ 1) : (A.place Δ s 0).valid := by
  intro i
  have hi := (hA i).compact
  refine ⟨fun j => placeTest_compact _ _ _ (hi j),fun j x hx => ?_,fun j k hjk => ?_⟩
  · obtain ⟨y,hy,rfl⟩ := Planar.Recovery.Layer.Match.Sphere.scale_support Δ s (hi j) hx
    have hp := (hA i).inside j y hy
    refine ⟨smul_ne_zero s.property.ne' hp.1,?_⟩
    rw [radius_smul s.property.le]
    exact (mul_le_of_le_one_left (show 0 ≤ radius y from Real.sqrt_nonneg _) hs).trans_lt hp.2
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨y,hy',rfl⟩ := Planar.Recovery.Layer.Match.Sphere.scale_support Δ s (hi j) hx
  obtain ⟨z,hz,he⟩ := Planar.Recovery.Layer.Match.Sphere.scale_support Δ s (hi k) hy
  have hzy : z = y := smul_right_injective (M := Point 2) s.property.ne' he
  exact Set.disjoint_left.mp ((hA i).disjoint hjk) hy' (hzy ▸ hz)

abbrev space (Q : FieldLaw 2) (Δ : ℝ) := Space (magneticExtension (normalizedKernel Q)) Δ

def value (Q : FieldLaw 2) (Δ : ℝ) (A : Table ι) : space Q Δ :=
  A.vector (magneticExtension (normalizedKernel Q)) Δ

theorem gram (hw : WardMoments (normalizedLaw Q))
    (hm : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hc : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (hA : A.valid) :
    Row.pair Q (row Q A) ((row Q A).invert Δ) = ‖value Q Δ A‖^2 := by
  rw [Row.pair_symm,inverted,← real_inner_self_eq_norm_sq,value,Table.gram hw hm hc hA hA]
  rw [normalizedLaw,ProbabilityMeasure.toMeasure_map,integral_map]
  · rfl
  · exact (continuous_const_smul _).aemeasurable
  have hi := Table.value_integrable hw ((A.invert Δ).join A)
  simp only [funext (Table.value_join _ _)] at hi
  exact hi.aestronglyMeasurable

theorem size (hw : WardMoments (normalizedLaw Q))
    (hm : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hc : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension (normalizedKernel Q)) Δ)
    (hA : A.valid) (hs : s.val ≤ 1) :
    Dual.size Q Δ s (row Q A) =
      ‖flow (magneticExtension (normalizedKernel Q)) Δ s.val (value Q Δ A)‖^2 := by
  rw [Dual.size,shifted,gram hw hm hc (scale_valid hA Δ hs),value,Table.vector_place hc hb hA hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
