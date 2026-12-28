module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Other
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Family

/-! The same physically realized order yields the entire grading
including the neutral label. A magnetic vacuum is automatically in
that neutral space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter Function
open Selection.Threshold (Fiber)
open Mixing (Order PositivePlane)
open Signed (Label Sector)
open scoped InnerProductSpace

variable {ι Γ : Type*} [AddCommGroup Γ] {u : Ultrafilter ι} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P (u : Filter ι)} (H : Sector P Γ) (ha : PositivePlane A)
  (ho : ∀ k, Order P (H.charge k)) {Ω : P.E}

def opposite (k : Label Γ) : Label Γ := ⟨-k.val,neg_ne_zero.mpr k.property⟩

theorem twice (k : Label Γ) : opposite (opposite k) = k :=
  Subtype.ext (neg_neg _)

include ha ho

theorem projections : Projections (fun k => P.project (H.charge k)) :=
  ⟨fun i => symmetric (ho i),fun i => Model.project (ho i),
    fun _ j hij => other ha (ho j) (H.distinct.ne hij.symm)⟩

def angle : Grading Γ P.E := (projections H ha ho).grade

theorem charge (k : Label Γ) : (angle H ha ho).part k.val = P.project (H.charge k) :=
  (projections H ha ho).present k.property

theorem vacuum (hΩ : Ω ∈ P.magnetic) : (angle H ha ho).part 0 Ω = Ω := by
  change (projections H ha ho).part 0 Ω = Ω
  rw [Projections.zero]
  exact (projections H ha ho).fixed (fun k => (P.mem_magnetic.mp hΩ) (H.charge k))

theorem cone (i : Γ) (x : P.E) (hx : x ∈ P.positive) :
    (angle H ha ho).part i x ∈ P.positive :=
  (projections H ha ho).part_positive P.closed (fun k _ => positive ha (ho k))
    (fun k => (ho k).complement) i x hx

theorem preserve (k : Label Γ) (T : P.E →L[ℝ] P.E)
    (ht : ∀ x ∈ P.positive, T x ∈ P.positive) (x : P.E) (hx : x ∈ P.positive) :
    (angle H ha ho).select k.val T x ∈ P.positive := by
  have he := ho k
  have hz : 0 ∈ P.positive := (he.dual _).mpr fun _ _ => by rw [inner_zero_left]
  refine (angle H ha ho).positive _ _ P.closed hz ?_ (cone H ha ho) ht x hx
  intro y hy z hz'
  refine (he.dual _).mpr fun w hw => ?_
  rw [inner_add_left]
  exact add_nonneg ((he.dual _).mp hy w hw) ((he.dual _).mp hz' w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
