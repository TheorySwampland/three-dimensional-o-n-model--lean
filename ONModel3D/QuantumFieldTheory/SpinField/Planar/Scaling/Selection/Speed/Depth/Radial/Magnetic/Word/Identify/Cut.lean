module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Bound

/-! On the active graph range, use the actual lattice moment on
plain families and keep the terminal trial on marked families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify

open Filter Network Critical NonGaussian
open QFTInfra.Foundation (Point Config radius)
open Equator.Rigid (Measured axialUnit normalizedKernel Growth)
open scoped Classical Topology

variable {ν : Collision.State} {κ : Type*} {F : Flow.Frame κ} {β : ℝ}

/-- The zero coefficient at fixed actual depth and graph threshold. -/
def record (hν : IsFreeBoundaryState betaChi ν) (F : Flow.Frame κ)
    (hβ : 0 ≤ β) (a : Spacing) (L : ℝ) (T : Table.Map F.Tone) : Table.Map F.Tone :=
  let f := fun t : F.Tone => if F.size t ≤ L then
    if Flow.Plain t.val.val then lattice hν a t.val.val / Flow.load F.ratio.val F.cost β t.val.val
    else T t else 0
  have hm : Measurable f := by
    have ht : Measurable fun t : F.Tone => t.val.val :=
      measurable_subtypeVal.comp measurable_subtypeVal
    exact Measurable.ite (measurableSet_le F.measurable_tone measurable_const)
      (Measurable.ite (ht measurableSet_plain) (((measurable_lattice hν a).comp ht).div
        ((Flow.measurable_load _ _).comp (measurable_const.prodMk ht))) (Table.measurable T))
      measurable_const
  let K := (plain_bound hν F hβ a L).choose
  have hk := (plain_bound hν F hβ a L).choose_spec
  Table.ofBound f hm (max K ‖T‖) fun t => by
    unfold f
    split_ifs with h h'
    · exact (hk.2 t h h').trans (le_max_left _ _)
    · exact (Table.norm_eval_le T t).trans (le_max_right _ _)
    · rw [norm_zero]
      exact hk.1.trans (le_max_left _ _)

theorem record_eq (hν : IsFreeBoundaryState betaChi ν) (hβ : 0 ≤ β) (a : Spacing)
    (L : ℝ) (T : Table.Map F.Tone) (t : F.Tone) :
    record hν F hβ a L T t = if F.size t ≤ L then
      if Flow.Plain t.val.val then lattice hν a t.val.val / Flow.load F.ratio.val F.cost β t.val.val
      else T t else 0 := rfl

theorem reads (hν : IsFreeBoundaryState betaChi ν) (hβ : 0 ≤ β)
    (a : ℕ → Spacing) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (T : ℕ → Table.Map F.Tone) :
    Reads hν F β a (fun n => record hν F hβ (a n) (L n) (T n)) := by
  intro t hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hL.eventually_ge_atTop (F.size t)] with n hn
  simp only [record_eq,ite_eq_left hn,ite_eq_left hp,
    mul_div_cancel₀ _ (Flow.load_pos F.ratio.property F.cost_pos _ _).ne',sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify
end
