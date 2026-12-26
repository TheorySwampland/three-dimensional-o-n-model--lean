module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General

/-! The shell estimates and both returns hold on the same selected
field. The two-centre coefficient in charge two remains positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter Scaling
open Scaling.FirstZero.Orbit (Cycle SelectedAt unitReading)
open scoped Topology

variable {ν : History.State} (A : Sample.Family ν) {q : Cycle} (ho : Sample.Recurrent A q)

include ho in
theorem distant :
    Tendsto (profile A q.main) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := distant_bound A
  refine squeeze_zero' ?_ ?_ ((tendsto_id (α := ℝ)).const_div_atTop C)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact (profile_pos A ho.visits.centre hr).le
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (le_div_iff₀' (zero_lt_one.trans_le hr)).mpr (hc _ hr)

theorem selected :
    SelectedAt ν A.S A.z (A.F q.main) (gauge A ho) q :=
  ⟨⟨A.sample q.main, control A ho, le_rfl, fun {_ _} => kernel_eq_reading A q.main,ho.first⟩,
    ho.strict,ho.inner,ho.outer,fun _ => inside A ho,fun _ => outside A ho,distant A ho⟩

theorem exists_bounded (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (h : ¬ PowerBound ν) :
    ∃ (S : LatticeFamily) (z : Collision.UnitFn) (μ : FieldLaw 2)
      (Γ : Collision.Ring.Gauge) (q : Cycle),
      SelectedAt ν S z μ Γ q ∧ Collision.Ring.BoxBound ν z Γ ∧ 0 < unitReading μ 2 := by
  obtain ⟨A⟩ := Sample.exists_family hν h
  obtain ⟨q,hq⟩ := A.exists_recurrent
  exact ⟨_,_,_,_,_,selected A hq,bound A hq,hq.second⟩

theorem exists_selected (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (h : ¬ PowerBound ν) :
    ∃ (S : LatticeFamily) (z : Collision.UnitFn) (μ : FieldLaw 2)
      (Γ : Collision.Ring.Gauge) (q : Cycle),
      SelectedAt ν S z μ Γ q ∧ 0 < unitReading μ 2 := by
  obtain ⟨S,z,μ,Γ,q,hs,_,hp⟩ := exists_bounded hν h
  exact ⟨S,z,μ,Γ,q,hs,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
