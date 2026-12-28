module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Real

/-!
# Geometric translations on the separated quotient

A translation of the displacement is determined by testing against
all remaining labels. Consequently the construction does not require
a linear choice of difference quotients on the lattice.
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

variable {P : System ν z n E} {x y : E} {v w : Point 2}

open Grading

open Tier (Space basis)
namespace Readings

variable (R : Readings P) (A : Symmetry P)

include A in
theorem separated (x : P.carrier) (h : ∀ z : Space, z ≠ 0 → ∀ y, R.G z x y = 0) : x = 0 := by
  have h₁ := h (basis 2) (norm_ne_zero_iff.mp ((Tier.basis_unit 2).trans_ne one_ne_zero))
    (A.J (basis 2) x)
  have h₂ := R.plane A 2 one_pos x x
  rw [one_smul, A.orient_last] at h₂
  exact (P.quotient_positive R.twist R.growing 1 one_pos).zero (h₂.symm.trans h₁)

def Complete : Prop := ∀ i x, ∃ y, R.Derivative i x y

variable {R A} {i : Fin 3}

theorem Derivative.project (h : R.Derivative i x y) :
    R.Derivative i x (P.project y) := by
  intro v hv z
  rw [R.pair_project, h _ hv]

theorem Derivative.unique (h : R.Derivative i x y) {y' : E} (h' : R.Derivative i x y')
    (A : Symmetry P) : P.project y = P.project y' := by
  apply sub_eq_zero.mp
  apply R.separated A
  intro v hv z
  have hv' := (map_ne_zero_iff point point.injective).mpr hv
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (h.project _ hv' z).symm.trans (h'.project _ hv' z)

namespace Complete

variable (h : R.Complete)

def D (A : Symmetry P) (i : Fin 3) : Module.End ℝ P.carrier where
  toFun x := P.project (h i x).choose
  map_add' x y := by
    rw [← map_add]
    exact (h i _).choose_spec.unique ((h i x).choose_spec.add (h i y).choose_spec) A
  map_smul' b x := by
    rw [RingHom.id_apply, ← map_smul]
    exact (h i _).choose_spec.unique ((h i x).choose_spec.smul b) A

theorem derivative (A : Symmetry P) (i : Fin 3) (x : P.carrier) :
    R.Derivative i x (h.D A i x) :=
  (h i x).choose_spec.project

theorem degree (A : Symmetry P) (i : Fin 3) (x : P.carrier) (hx : x ∈ P.quotient.space p) :
    h.D A i x ∈ P.quotient.space (p+1) :=
  (h.derivative A i x).degree A hx

theorem actual (A : Symmetry P) (i : Fin 3) (x y : P.carrier) {z : Space} (hz : z ≠ 0) :
    fderiv ℝ (fun v => R.G v x y) z (basis i) = R.G z (h.D A i x) y := by
  have hp := (map_ne_zero_iff point point.injective).mpr hz
  have hd : DifferentiableAt ℝ (fun v => R.pair v x y) (point.toContinuousLinearMap z) :=
    (R.pair_analytic _ _ hp).differentiableAt
  change fderiv ℝ ((fun v => R.pair v x y) ∘ point.toContinuousLinearMap) z (basis i) = _
  rw [fderiv_comp _ hd point.toContinuousLinearMap.differentiableAt,
    point.toContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun v => R.pair v x y) (point z) (point (basis i)) = _
  rw [point_axis]
  exact h.derivative A i x _ hp y

theorem line (A : Symmetry P) (z : Space) (hz : z ≠ 0) (u : Space) (x y : P.carrier) :
    HasDerivAt (fun t : ℝ => R.G (z+t • u) x y) (R.G z (Tier.Ward.physical (h.D A) u x) y) 0 := by
  have he : u = u 0 • basis 0 + u 1 • basis 1 + u 2 • basis 2 := by
    ext i
    fin_cases i <;> simp [basis]
  have hd : HasDerivAt (fun t : ℝ => R.G (z+t • u) x y)
      (fderiv ℝ (fun v => R.G v x y) z u) 0 :=
    (R.analytic x y hz).differentiableAt.hasFDerivAt.hasLineDerivAt u
  refine hd.congr_deriv ?_
  conv_lhs => rw [he]
  simp only [Tier.Ward.physical, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h.actual A _ x y hz]

end Complete

theorem complete_of_span (R : Readings P) {ι : Type} (g : ι → E)
    (hg : Submodule.span ℝ (Set.range g) = ⊤)
    (h : ∀ i j, ∃ y, Secant.Represents (P.source (g j)) (P.source y) i) :
    R.Complete := by
  intro i x
  have hx : x ∈ Submodule.span ℝ (Set.range g) := by rw [hg]; trivial
  induction hx using Submodule.span_induction with
  | mem x he =>
    obtain ⟨j, rfl⟩ := he
    obtain ⟨y, hy⟩ := h i j
    exact ⟨-y, R.derivative_of_secant hy⟩
  | zero => exact ⟨0, R.derivative_zero i⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, ha.add hb⟩
  | smul b x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨b • a, ha.smul b⟩

end Readings

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
