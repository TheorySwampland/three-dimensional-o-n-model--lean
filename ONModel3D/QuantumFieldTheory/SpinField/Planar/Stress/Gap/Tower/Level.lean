module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.System

/-!
# Degree subspaces and the common null subspace

Every finite degree uses both the given representative and its
physical reflection. The filtration is exhaustive and includes
the common null space at every real level.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

open Grading

namespace System

variable (P : System ν z n E) {x y : E}

theorem sub (x y : E) : (P.source (x - y)).X = (P.source x).X - (P.source y).X := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, P.add, P.smul, neg_one_smul, sub_eq_add_neg]

theorem zero_null : (P.source 0).Null :=
  (PointSource.null_congr (V := PointSource.zero n) P.zero).mpr (PointSource.zero_null n)

def space (p : ℝ) : Submodule ℝ E where
  carrier := {x | (P.source x).Degree p}
  zero_mem' := P.zero_null.degree p
  add_mem' {x y} hx hy :=
    (PointSource.degree_congr (V := (P.source x).add (P.source y)) (P.add x y)).mpr
      (PointSource.Degree.add hx hy)
  smul_mem' b x hx :=
    (PointSource.degree_congr (V := (P.source x).smul b) (P.smul b x)).mpr
      (PointSource.Degree.smul hx b)

theorem mem_space : x ∈ P.space p ↔ (P.source x).Degree p := Iff.rfl

theorem space_mono : Monotone P.space :=
  fun _ _ hp _ hx => PointSource.Degree.mono hx hp

theorem covers (x : E) : ∃ p, x ∈ P.space p := P.degree x

def null : Submodule ℝ E where
  carrier := {x | (P.source x).Null}
  zero_mem' := P.zero_null
  add_mem' {x y} hx hy :=
    (PointSource.null_congr (V := (P.source x).add (P.source y)) (P.add x y)).mpr
      (PointSource.Null.add hx hy)
  smul_mem' b x hx :=
    (PointSource.null_congr (V := (P.source x).smul b) (P.smul b x)).mpr
      (PointSource.Null.smul hx b)

theorem mem_null : x ∈ P.null ↔ (P.source x).Null := Iff.rfl

theorem null_le (p : ℝ) : P.null ≤ P.space p :=
  fun _ hx => PointSource.Null.degree hx p

theorem sub_null : x - y ∈ P.null ↔ ((P.source x).sub (P.source y)).Null :=
  PointSource.null_congr (P.sub x y)

theorem mem_iff (h : x - y ∈ P.null) : x ∈ P.space p ↔ y ∈ P.space p := by
  have h' := P.null_le p h
  exact ⟨fun hx => by simpa only [sub_sub_cancel] using (P.space p).sub_mem hx h',
    fun hy => by simpa only [sub_add_cancel] using (P.space p).add_mem h' hy⟩

def model (p : ℝ) : Layer.Model ν n (P.space p) p P.plane where
  left x := P.source x
  right x := reflected (P.source x)
  inner x := x.property
  outer x := reflected_degree x.property
  pair _ hu x y := P.plane_mirror hu x y

def restrict (L : Submodule ℝ E) : System ν z n L where
  free := P.free
  source x := P.source x
  add x y := P.add x y
  smul b x := P.smul b x
  degree x := P.degree x
  singlet x := P.singlet x
  invisible x := P.invisible x
  regular x y := P.regular x y

theorem restrict_plane (L : Submodule ℝ E) (r : ℝ) (x y : L) :
    (P.restrict L).plane r x y = P.plane r x y := rfl

theorem restrict_space (L : Submodule ℝ E) (p : ℝ) (x : L) :
    x ∈ (P.restrict L).space p ↔ (x : E) ∈ P.space p := Iff.rfl

theorem restrict_separated {L : Submodule ℝ E} (h : Disjoint L P.null) :
    ∀ x, ((P.restrict L).source x).Null → x = 0 :=
  fun x hx => Subtype.ext (Submodule.disjoint_def.mp h x x.property hx)

end System

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
