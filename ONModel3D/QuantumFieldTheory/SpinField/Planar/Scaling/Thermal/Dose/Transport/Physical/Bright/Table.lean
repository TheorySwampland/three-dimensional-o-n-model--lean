module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Sandwich
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cone.Layer

/-! Nonnegative finite matrices preserve the physical cone after compression.
This applies in particular to the reference projections of the digit tables. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

open Equator.Loop.Time.Light Equator.Contact.Outer.Multiply
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config)
open Equator.Loop.Time.Light.Plane (nested nested_le realize Hilbert)
open Equator.Loop.Time.Light.Recover (pullback pullback_inner)
open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

variable {D : Index → Finset Bit}

private theorem table_low (A : Rows.Table D) (ha : ∀ p x y, 0 ≤ A.matrix p x y)
    {ξ : Ultra.sections Wave.Layer} (hξ : Low ξ) : Low (Ultra.act A.family ξ) := by
  intro p x
  rw [← nonneg_iff,Ultra.act_apply]
  by_cases hp : D p ⊆ Patch.total p
  · rw [A.family_apply hp]
    simp only [Wave.onRegion,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Matrix.of_apply,Matrix.one_apply]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (ha _ _ _) ?_) ((nonneg_iff _).mpr (hξ _ y))
    split
    · exact zero_le_one
    exact le_rfl
  · change 0 ≤ (Edge.Coarse.act (D p) _ p _).ofLp x
    rw [Edge.Coarse.act,dite_eq_right hp,zero_apply]
    exact le_rfl

theorem reference_nonneg (ν : ProbabilityMeasure Config) {A B : Rows.Sites}
    (h : ∀ i, A i ⊆ B i) (k : ℕ → ℕ) (p : Index) (x y) :
    0 ≤ (Rows.referenceTable ν h k).matrix p x y := by
  simp only [Rows.referenceTable,referenceAt,Matrix.reindex_apply,Matrix.submatrix_apply,
    controlledReference,controlled_apply]
  split
  · exact Complex.zero_le_real.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact le_rfl

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "H" => Hilbert hν v₀ ht
local notation "i₀" => realize hν v₀ ht
local notation "P₀" => upper hν hW ht

include hu in
private theorem exists_low {x : H} (hx : x ∈ P₀) :
    ∃ ξ, Low ξ ∧ i₀ x = Ultra.vector V ξ := by
  obtain ⟨ξ,hξ,he⟩ := cone_section hu hx
  refine ⟨_,hξ.push,?_⟩
  rw [← Plane.embed_toWhole hν hW ht,← he,Plane.embed_vector]

include hu in
theorem read_keeps {N : Set ℂ → VonNeumannAlgebra H} {R : VonNeumannAlgebra H}
    {X Y : Set ℂ} (B : Board N R P₀ X Y) (A : Rows.Table D) (ha : ∀ p x y, 0 ≤ A.matrix p x y) :
    ∀ x ∈ P₀, pullback i₀ (A.read V) x ∈ P₀ := by
  intro x hx
  obtain ⟨ξ,hξ,he⟩ := exists_low hν hu hW ht hx
  obtain ⟨f,hf⟩ := B.E.surjective (pullback i₀ (A.read V) x)
  rw [← hf,B.cone,positive_dual]
  intro g hg
  obtain ⟨η,hη,hi⟩ := exists_low hν hu hW ht ((B.cone g).mpr hg)
  rw [← B.E.inner_map_map,hf,pullback_inner,he,hi,Rows.Table.read,Ultra.operator_vector]
  exact hη.pair (table_low A ha hξ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright
end
