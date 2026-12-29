module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate

/-! At the first possible translation defect, variation of the
posterior and variation of the coordinates both drop out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (propagate higher higher_gain Same)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular reverse)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

def translated (u : Site) : Series (Fin r) (Dual ℝ (regular v.fixed)) :=
  linear (Dual.transpose (shiftMap v.fixed v.homogeneous u)) s.dynamics.Q

theorem translated_term (u : Site) (d : Fin r →₀ ℕ) (x : regular v.fixed) :
    term d (translated s u) x =
      term d s.dynamics.Q (shiftMap v.fixed v.homogeneous u x) := rfl

theorem propagated (u : Site) :
    propagate s.dynamics.F (s.dynamics.T s.dynamics.potential) (translated s u) =
    translated s (width m • u) := by
  let S := fun j => shiftMap v.fixed v.homogeneous j
  let T := s.dynamics.T s.dynamics.potential
  let a := Letter.step s.dynamics.F
  have he : change a (translated s u) =
      linear (Dual.transpose (S u)) (change a s.dynamics.Q) := by
    apply Series.ext
    intro d
    simp only [translated,change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn,
      term_linear,map_sum,map_smul,S]
  have ht :
      propagate s.dynamics.F T (translated s u) = linear (Dual.transpose (S (width m • u)))
        (propagate s.dynamics.F T s.dynamics.Q) := by
    apply Series.ext
    intro d
    change term d (lift (fun e => Dual.transpose (T e)) (change a (translated s u))) = _
    rw [he,lift_term,term_linear,propagate,lift_term,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    apply LinearMap.ext
    intro x
    change term e.2 (change a s.dynamics.Q) (S u (T e.1 x)) =
      term e.2 (change a s.dynamics.Q) (T e.1 (S (width m • u) x))
    exact congrArg _ (posterior_translate s u e.1 x).symm
  rw [show propagate s.dynamics.F T s.dynamics.Q = s.dynamics.Q from s.dynamics.law.fixed] at ht
  exact ht

theorem first_step (d : Fin r →₀ ℕ) (u : Site)
    (h : Same d.degree (translated s u) s.dynamics.Q) (x : regular v.fixed) :
    discrepancy (v := v) (term d s.dynamics.Q) (width m • u) x =
      discrepancy (v := v) (term d s.dynamics.Q) u (reverse v.estimates x) := by
  let T := s.dynamics.T s.dynamics.potential
  let A := fun j => Dual.transpose (T j)
  have he := higher_gain s.dynamics.graph.zero s.dynamics.graph.flat A h d (Nat.lt_succ_self _)
  have hg := DFunLike.congr_fun he x
  change term d (propagate s.dynamics.F T (translated s u)) x -
    term d (translated s u) (T 0 x) =
    term d (propagate s.dynamics.F T s.dynamics.Q) x - term d s.dynamics.Q (T 0 x) at hg
  have hP : propagate s.dynamics.F T (translated s u) = translated s (width m • u) :=
    propagated s u
  have hQ : propagate s.dynamics.F T s.dynamics.Q = s.dynamics.Q := s.dynamics.law.fixed
  have hT : T 0 = reverse v.estimates := (s.dynamics.posterior _ s.dynamics.initial).approaches.start
  rw [hP,hQ,hT,translated_term,translated_term] at hg
  rw [discrepancy_apply,discrepancy_apply]
  rwa [← sub_eq_zero,sub_sub_sub_comm,sub_eq_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
