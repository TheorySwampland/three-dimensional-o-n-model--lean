module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict.Defect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Sign
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign

/-! At fixed positive charge the defect is positive semidefinite in
the two opposite tests. Dropping a nonnegative square after expanding
its determinant controls the diagonal moment by an off-diagonal one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision Filter StatisticalMechanics.PhaseDiagram.Decay
open NonGaussian.Harmonic.Magnetic (mesh)
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail} {p a u v w : RealTest}

theorem Orbit.Sample.defect_fixed_sq_le (h : Orbit.Sample ν S z μ Δ U) (hp : Window p)
    (hu : HasCompactSupport ⇑u) (hv : HasCompactSupport ⇑v) :
    defect μ p p u v ^ 2 ≤ defect μ p p u u * defect μ p p v v := by
  refine le_of_tendsto_of_tendsto' ((tendsto_defect h.limit p p u v).pow 2)
    ((tendsto_defect h.limit p p u u).mul (tendsto_defect h.limit p p v v)) fun j => ?_
  rw [law_defect ν h.raw z (mesh j) hp.1 hu hv, law_defect ν h.raw z (mesh j) hp.1 hu hu,
    law_defect ν h.raw z (mesh j) hp.1 hv hv, mul_pow, mul_mul_mul_comm (2 : ℝ) _ 2 _, ← sq]
  exact mul_le_mul_of_nonneg_left
    (Graph.State.deficit_sq_le (NonGaussian.Threshold.state_of_free h.free) (by decide)
      (Split.weight_nonneg z (mesh j) hp) _ _) (sq_nonneg _)

namespace Side

private theorem diagonal (h : Orbit.Sample ν S z μ Δ U) (hp : Window p)
    (ha : Window a) (hw : Window w) (hg : 0 < (moment μ [p] [w]).re) :
    (moment μ [p,p] [a,a]).re * (moment μ [p] [w]).re ≤
      2 * (moment μ [p] [a]).re * (moment μ [p,p] [a,w]).re := by
  have hn : 0 ≤ (moment μ [p,p] [w,w]).re :=
    h.regular.stable.nonneg [⟨p,hp⟩,⟨p,hp⟩] [⟨w,hw⟩,⟨w,hw⟩]
  have hb := (h.defect_fixed_sq_le hp ha.1 hw.1).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ hn) (h.regular.defect_nonneg hp hp ha ha))
  unfold defect at hb
  apply le_of_mul_le_mul_right _ hg
  linarith only [hb, sq_nonneg (moment μ [p,p] [a,w]).re]

theorem join_bound (h : Orbit.Sample ν S z μ Δ U) (hp : Window p)
    (hu : Window u) (hv : Window v) (hw : Window w) (hg : 0 < (moment μ [p] [w]).re) :
    (moment μ [p,p] [u,v]).re * (moment μ [p] [w]).re ≤
      2 * (moment μ [p] [u+v]).re *
        ((moment μ [p,p] [u,w]).re + (moment μ [p,p] [w,v]).re) := by
  have hm : (moment μ [p,p] [u,v]).re ≤ (moment μ [p,p] [u+v,u+v]).re := by
    rw [moment_add_right h.regular.products, Complex.add_re,
      moment_comm_right μ u (u+v), moment_add_right h.regular.products, Complex.add_re,
      moment_comm_right μ v u]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left
      (h.regular.stable.nonneg [⟨p,hp⟩,⟨p,hp⟩] [⟨u,hu⟩,⟨u,hu⟩]))
      (h.regular.stable.nonneg [⟨p,hp⟩,⟨p,hp⟩] [⟨v,hv⟩,⟨u+v,window_add hu hv⟩])
  refine (mul_le_mul_of_nonneg_right hm hg.le).trans
    ((diagonal h hp (window_add hu hv) hw hg).trans_eq ?_)
  rw [moment_add_right h.regular.products u v [p,p] [w], Complex.add_re,
    moment_comm_right μ v w]

end Side
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
