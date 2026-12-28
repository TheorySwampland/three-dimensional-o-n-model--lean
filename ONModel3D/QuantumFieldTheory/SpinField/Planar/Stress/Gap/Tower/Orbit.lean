module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Quotient

/-! # Signed permutations and their action on the quotient -/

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

variable {ι : Type} {Y : ι → PointSource n} {P : System ν z n E}

def orbit (Y : ι → PointSource n) (i : Motion × ι) : PointSource n :=
  i.1.move (Y i.2)

theorem Family.orbit_family (h : Family ν z Y) (hν : IsFreeBoundaryState betaChi ν) :
    Family ν z (orbit Y) := by
  refine ⟨fun i => i.1.singlet (h.singlet i.2), fun i => i.1.invisible hν (h.invisible i.2),
    fun i => ?_⟩
  obtain ⟨p, hp⟩ := h.degree i.2
  exact ⟨p, i.1.degree hp⟩

theorem orbit_stable (Y : ι → PointSource n) (g : Motion)
    {f : ℕ → Observable} (hf : f ∈ span (orbit Y)) : g.act f ∈ span (orbit Y) := by
  unfold span at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,i⟩, rfl⟩ := hf
    exact Submodule.subset_span ⟨(g.product k,i), (g.act_comp k (Y i).X).symm⟩
  | zero => rw [map_zero]; exact (span (orbit Y)).zero_mem
  | add f l _ _ hf hl =>
    rw [map_add]
    exact (span (orbit Y)).add_mem hf hl
  | smul b f _ hf =>
    rw [map_smul]
    exact (span (orbit Y)).smul_mem b hf

structure Symmetry (P : System ν z n E) where
  act : Motion → Module.End ℝ E
  value : ∀ g x, (P.source (act g x)).X = g.act (P.source x).X

def orbit_symmetry {T : System ν z n (span (orbit Y))}
    (h : ∀ x, (T.source x).X = x.val) : Symmetry T where
  act g := g.act.restrict fun _ hx => orbit_stable Y g hx
  value g x := by rw [h, h]; rfl

namespace Symmetry

variable (A : Symmetry P)

theorem degree (g : Motion) (x : E) (hx : x ∈ P.space p) : A.act g x ∈ P.space p :=
  (PointSource.degree_congr (V := g.move (P.source x)) (A.value g x)).mpr (g.degree hx)

theorem null (g : Motion) (x : E) (hx : x ∈ P.null) : A.act g x ∈ P.null :=
  (PointSource.null_congr (V := g.move (P.source x)) (A.value g x)).mpr (g.null.mpr hx)

def rotate (g : Motion) : Module.End ℝ P.carrier :=
  P.project.comp ((A.act g).comp P.carrier.subtype)

theorem rotate_project (g : Motion) (x : E) :
    A.rotate g (P.project x) = P.project (A.act g x) := by
  have h := A.null g _ (P.sub_project x)
  rw [map_sub] at h
  have hz := P.project_eq_zero.mpr h
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

theorem project_of_eq {x y : E} (h : (P.source x).X = (P.source y).X) :
    P.project x = P.project y := by
  rw [← sub_eq_zero, ← map_sub, P.project_eq_zero]
  apply (PointSource.null_congr (V := P.source 0) _).mpr P.zero_null
  rw [P.sub, h, sub_self, P.zero]

theorem rotate_product (g k : Motion) (x : P.carrier) :
    A.rotate g (A.rotate k x) = A.rotate (g.product k) x := by
  change A.rotate g (P.project (A.act k x)) = P.project (A.act (g.product k) x)
  rw [A.rotate_project]
  apply project_of_eq
  rw [A.value, A.value, A.value, g.act_comp]

theorem rotate_identity (x : P.carrier) : A.rotate Motion.identity x = x := by
  change P.project (A.act Motion.identity x) = x
  refine (project_of_eq ?_).trans (P.project_val x)
  rw [A.value]
  funext j σ
  rw [Motion.act_apply, Motion.one, Function.comp_id]

theorem rotate_stable (g : Motion) (x : P.carrier) (hx : x ∈ P.quotient.space p) :
    A.rotate g x ∈ P.quotient.space p :=
  P.project_degree.mpr (A.degree g x hx)

theorem rotate_inverse (g : Motion) (x : P.carrier) :
    A.rotate g.inverse (A.rotate g x) = x := by
  rw [A.rotate_product]
  change P.project (A.act (g.inverse.product g) x) = x
  refine (project_of_eq ?_).trans (P.project_val x)
  rw [A.value, ← Motion.act_comp, Motion.act_inverse]

theorem rotate_inverse' (g : Motion) (x : P.carrier) :
    A.rotate g (A.rotate g.inverse x) = x := by
  rw [A.rotate_product]
  change P.project (A.act (g.product g.inverse) x) = x
  refine (project_of_eq ?_).trans (P.project_val x)
  rw [A.value]
  funext j σ
  rw [Motion.act_apply, Motion.compose, g.cancel', Function.comp_id]

def equiv (g : Motion) : P.carrier ≃ₗ[ℝ] P.carrier where
  toLinearMap := A.rotate g
  invFun := A.rotate g.inverse
  left_inv := A.rotate_inverse g
  right_inv := A.rotate_inverse' g

end Symmetry

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
