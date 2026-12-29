module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Core
public import UniqueCFT.Entropy.Kosaki.Kaplansky.Strong

/-! The real vacuum graph of a disk algebra, with both coordinates
present. The first coordinate is one-to-one by cyclicity of the
exterior, and has dense range by cyclicity of the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Graph

open Filter Function
open scoped InnerProductSpace Topology
open Selection.Threshold (Fiber)
open Delete.Exterior (Motion)
open ContinuousLinearMap (adjoint)
open UniqueCFT.Entropy.Kosaki.Kaplansky (graph graphMap graph_closed)

variable {P : Fiber} [CompleteSpace P.E]

abbrev Algebra (P : Fiber) [CompleteSpace P.E] := StarSubalgebra ℝ (P.E →L[ℝ] P.E)

abbrev Pair (P : Fiber) := UniqueCFT.Entropy.Kosaki.Kaplansky.Space (Unit ⊕ Unit) P.E

def pair (Ω : P.E) (X : P.E →L[ℝ] P.E) : Pair P := graph (fun _ : Unit => Ω) X

def space (M : Algebra P) (Ω : P.E) : Submodule ℝ (Pair P) :=
  (graphMap M (fun _ : Unit => Ω)).range.topologicalClosure

instance complete (M : Algebra P) (Ω : P.E) : CompleteSpace (space M Ω) :=
  isClosed_closure.completeSpace_coe

def outside (M : Algebra P) : Algebra P := StarSubalgebra.centralizer ℝ (M : Set _)

def Cyclic (M : Algebra P) (Ω : P.E) : Prop := DenseRange (fun X : M => X.val Ω)

def first : Pair P →L[ℝ] P.E := PiLp.proj 2 _ (.inl ())

def second : Pair P →L[ℝ] P.E := PiLp.proj 2 _ (.inr ())

def left (M : Algebra P) (Ω : P.E) : space M Ω →L[ℝ] P.E :=
  first.comp (space M Ω).subtypeL

def right (M : Algebra P) (Ω : P.E) : space M Ω →L[ℝ] P.E :=
  second.comp (space M Ω).subtypeL

variable {M : Algebra P} {Ω : P.E} {X Y : P.E →L[ℝ] P.E}

theorem member (Ω : P.E) (h : X ∈ M) : pair Ω X ∈ space M Ω :=
  subset_closure (show pair Ω X ∈ (graphMap M (fun _ : Unit => Ω)).range from ⟨⟨X,h⟩,rfl⟩)

theorem dense (h : Cyclic M Ω) : DenseRange (left M Ω) := by
  intro x
  refine closure_mono ?_ (h x)
  rintro _ ⟨z,rfl⟩
  exact ⟨⟨_,member Ω z.property⟩,rfl⟩

theorem commute (hx : X ∈ M) (hy : Y ∈ outside M) (v : P.E) : X (Y v) = Y (X v) :=
  DFunLike.congr_fun (((StarSubalgebra.mem_centralizer_iff ℝ).mp hy X hx).1) v

theorem pairing (hy : Y ∈ outside M) (z : space M Ω) :
    ⟪right M Ω z,Y Ω⟫_ℝ = ⟪Ω,Y (left M Ω z)⟫_ℝ := by
  let S := {w : Pair P | ⟪second w,Y Ω⟫_ℝ = ⟪Ω,Y (first w)⟫_ℝ}
  have hc : IsClosed S := isClosed_eq (second.continuous.inner continuous_const)
    (continuous_const.inner (Y.continuous.comp first.continuous))
  refine closure_minimal ?_ hc z.property
  rintro _ ⟨a,rfl⟩
  change ⟪star a.val Ω,Y Ω⟫_ℝ = ⟪Ω,Y (a.val Ω)⟫_ℝ
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    commute a.property hy]

theorem injective (h : Cyclic (outside M) Ω) : Function.Injective (left M Ω) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hr : right M Ω z = 0 := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_zero_left]
    refine DenseRange.induction_on h v (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const) fun a => ?_
    change ⟪right M Ω z,a.val Ω⟫_ℝ = 0
    rw [pairing a.property,hz,map_zero,inner_zero_right]
  apply Subtype.ext
  apply PiLp.ext
  rintro (_ | _)
  · exact hz
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Graph
end
