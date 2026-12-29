module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Erase.Iteration

/-! Every moving left energy coordinate satisfies the physical
one-site equation after stationary evaluation. An erased input dies
to the required order after finitely many ordinary backward steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open Letter.Period (StationaryCoordinates packet_backward_erases)
open Letter.Period.Mark.Slice (Order order_zero order_move order_top)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing)
open LocalTest (regular)
open Raise (kernel)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

local notation "B" => backward s.dynamics.b (s.dynamics.T s.dynamics.potential)

private theorem recover_step {x : Series (Fin r) (regular v.fixed)}
    (hx : ∀ i, a.eval M (p.row i (B x)) = 0) (i : EnergyIndex v d) :
    a.eval M (p.row i x) = 0 := by
  have h (j : EnergyIndex v d) :
      a.eval M (p.row j x) + ∑ k, a.eval M (z.increment j k) * a.eval M (p.row k x) = 0 := by
    have hp : a.eval M (p.row j (posterior s x)) = 0 :=
      (p.eval_change a M j (posterior s x)).symm.trans (hx j)
    have hr := congrArg (a.eval M) (p.motion j x)
    rw [rescale,LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul,hp,mul_zero,map_add,
      map_sum] at hr
    simpa only [map_mul] using hr.symm
  have hz (n : ℕ) (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) (hl : Order (a.eval M) n L)
      (j : EnergyIndex v d) : L (a.eval M (p.row j x)) = 0 := by
    induction n generalizing L j with
    | zero => exact order_zero (a.eval M) hl _
    | succ n ih =>
      have hv := congrArg L (h j)
      rw [map_add,map_sum,map_zero] at hv
      have hs : (∑ k, L (a.eval M (z.increment j k) * a.eval M (p.row k x))) = 0 :=
        sum_eq_zero fun k _ => ih _ (order_move (a.eval M) hl (z.zero j k)) k
      rwa [hs,add_zero] at hv
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  exact fun L => hz (M+1) L (order_top (a.eval M) (a.eval_tail M) L) i

theorem erased (u : Site) {x : Series (Fin r) (regular v.fixed)}
    (hx : lift (kernel s u) x = 0) (i : EnergyIndex v d) : a.eval M (p.row i x) = 0 := by
  let N := (Jet.box (Fin r) M).sup Finsupp.degree
  obtain ⟨k,hk⟩ := packet_backward_erases s u x hx N
  have hz : ∀ j, a.eval M (p.row j (B^[k] x)) = 0 :=
    p.eval_zero a M fun b hb => hk b (le_sup (f := Finsupp.degree) hb)
  clear hx hk
  induction k generalizing x i with
  | zero => exact hz i
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hz
    exact p.recover_step a M (fun j => ih j hz) i

theorem single_site (u : Site) (x : Series (Fin r) (regular v.fixed)) (i : EnergyIndex v d) :
    a.eval M (p.row i (lift (kernel s u) x)) = a.eval M (p.row i x) := by
  obtain ⟨hc,_⟩ := (posterior_agreement s).posterior v.interior v.dimension
  have hh : lift (kernel s u) (lift (kernel s u) x - x) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact repeat_on_tests (lift (kernel s u)) (hc.apply_twice u) x
  have hz := p.erased a M u hh i
  rwa [map_sub,map_sub,sub_eq_zero] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
