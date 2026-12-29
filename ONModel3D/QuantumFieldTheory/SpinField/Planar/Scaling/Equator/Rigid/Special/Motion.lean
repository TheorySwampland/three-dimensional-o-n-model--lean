module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Scale

/-! The same marked-word measurement applies both to dilation and to
the special conformal vector. No choice of the magnetic unit is made
during differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter QFTInfra.Foundation
open Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Cover (Sizes FixedRadius horizon)
open Trace (Motion)
open Speed (spacing)

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {a : Spacing}
    {n m : ℕ} {u h : ℝ}

def marks (q : Motion) (a : Spacing) (x : Fin n → Site) : Fin n → Point 2 :=
  q.field ∘ jointPoint a x

theorem work_dilation (ν : Mesh.Grid.Law) (a : Spacing) (l : Fin n → Fin 2)
    (x : Fin n → Site) :
    work ν a l x (marks .dilation a x) = Estimate.velocity ν l x := by
  have ha : 0 < a.val := a.property
  unfold work Estimate.velocity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change a.val * (x i j:ℝ) / (2*a.val) * Ward.jump ν l x i j =
    (x i j:ℝ) / 2 * Ward.jump ν l x i j
  field_simp

theorem marks_bound {i : Separate.Test} (q : Motion) (b : Spacing) (s : Sizes a u h m)
    (hi : FixedRadius ν i h) {x : Fin i.n → Site} (hx : x ∈ Tail.points ν a i) (j : Fin i.n) :
    ‖rescale a b (marks q a x) j‖ ≤ b.val * horizon a u := by
  cases q with
  | special => exact speed_bound b s hi hx j
  | dilation =>
    have hp : 0 < a.val := a.property
    have hb : 0 < b.val := b.property
    have hv : ‖marks .dilation a x j‖ ≤ a.val * horizon a u :=
      Ward.Stream.marked_norm a (s.points hi x hx) j
    rw [rescale,norm_smul,Real.norm_of_nonneg (div_nonneg hb.le hp.le)]
    exact (mul_le_mul_of_nonneg_left hv (div_nonneg hb.le hp.le)).trans_eq (by field_simp)

def derivative (ν : Mesh.Grid.Law) (q : Motion) (a : Spacing) (i : Separate.Test) : ℝ :=
  ∑ x ∈ Tail.points ν a i, Estimate.weight ν a i.f x * work ν a i.l x (marks q a x)

theorem derivative_eq (hν : IsFreeBoundaryState betaChi ν) (q : Motion)
    (a : Spacing) (i : Separate.Test) :
    derivative ν q a i = match q with
    | .dilation => Estimate.variationAt ν a i.l i.f
    | .special => variationAt ν a i.l i.f := by
  unfold derivative
  have he : (∑' x, Estimate.weight ν a i.f x * work ν a i.l x (marks q a x)) =
      ∑ x ∈ Tail.points ν a i, Estimate.weight ν a i.f x * work ν a i.l x (marks q a x) := by
    refine tsum_eq_sum fun x hx => ?_
    rw [not_not.mp (mt Tail.mem_points.mpr hx),zero_mul]
  rw [← he]
  cases q with
  | dilation =>
    simp only [work_dilation]
    exact Estimate.transported_eq i.l i.f a hν
  | special => exact transported_eq i.l i.f a hν

theorem derivative_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (q : Motion) (i : Separate.Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (spacing t).val ≤ 1 →
      |ConformalFieldTheory.Lattice.insert (boxLaw hν S t) i.l i.f (q.transport ∘ i.f) -
        derivative ν q (spacing t) i| ≤ C * (spacing t).val ^ 2 := by
  simp_rw [derivative_eq hν]
  cases q with
  | dilation => exact Estimate.variation_error i.l i.f hν hS
  | special => exact variation_error i.l i.f hν hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
