module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Bound.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Bound.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Difference

/-! The evaluated site equation and its finite differences hold
at every physical energy of the chosen cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates packet_backward_erases)
open Letter.Period.Mark.Slice (Order move order_zero order_move order_top)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)
open Raise (kernel)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {z : Frame s T d}
    (p : Rows z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

local notation "Back" => backward s.dynamics.b (s.dynamics.T s.dynamics.potential)

private theorem recover_step {x : Series (Fin r) (regular v.fixed)}
    (hx : ∀ i, a.eval M (p.row i (Back x)) = 0) (i : EnergyIndex v T d) :
    a.eval M (p.row i x) = 0 := by
  have h (j : EnergyIndex v T d) :
      a.eval M (p.row j x) + ∑ k, a.eval M (z.increment j k) * a.eval M (p.row k x) = 0 := by
    have hp : a.eval M (p.row j (posterior s x)) = 0 :=
      (p.eval_change a M j (posterior s x)).symm.trans (hx j)
    have hr := congrArg (a.eval M) (p.motion j x)
    rw [rescale,LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul,hp,mul_zero,map_add,
      map_sum] at hr
    simpa only [map_mul] using hr.symm
  have hz (n : ℕ) (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) (hl : Order (a.eval M) n L)
      (j : EnergyIndex v T d) : L (a.eval M (p.row j x)) = 0 := by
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
    (hx : lift (kernel s u) x = 0) (i : EnergyIndex v T d) : a.eval M (p.row i x) = 0 := by
  let N := (Jet.box (Fin r) M).sup Finsupp.degree
  obtain ⟨k,hk⟩ := packet_backward_erases s u x hx N
  have hz : ∀ j, a.eval M (p.row j (Back^[k] x)) = 0 :=
    p.eval_zero a M fun b hb => hk b (le_sup (f := Finsupp.degree) hb)
  clear hx hk
  induction k generalizing x i with
  | zero => exact hz i
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hz
    exact p.recover_step a M (fun j => ih j hz) i

theorem single_site (u : Site) (x : Series (Fin r) (regular v.fixed)) (i : EnergyIndex v T d) :
    a.eval M (p.row i (lift (kernel s u) x)) = a.eval M (p.row i x) := by
  obtain ⟨hc,_⟩ := (posterior_agreement s).posterior v.interior v.dimension
  have hh : lift (kernel s u) (lift (kernel s u) x - x) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact repeat_on_tests (lift (kernel s u)) (hc.apply_twice u) x
  have hz := p.erased a M u hh i
  rwa [map_sub,map_sub,sub_eq_zero] at hz


theorem site_difference (i : EnergyIndex v T d) (u : Site) (k : ℕ) (w : Site)
    (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (p.row i (((increment v u)^k) (lift (kernel s w) x))) =
      a.eval M (p.row i (((increment v u)^k) x)) := by
  induction k generalizing w x with
  | zero =>
    rw [pow_zero]
    exact p.single_site a M w x i
  | succ k ih =>
    let D := increment (r := r) v u
    have h (y : Series (Fin r) (regular v.fixed)) :
        (D^(k+1)) y = (D^k) (linear (shiftMap v.fixed v.homogeneous u) y) - (D^k) y := by
      rw [pow_succ,mul_apply_eq_comp]
      exact map_sub (D^k) _ _
    rw [h,h,map_sub,map_sub,map_sub,map_sub,Raise.shifted_kernel,ih,ih]

local notation "B" => QuotientRing (Fin r) a.drift M

theorem leading_difference (L : Dual ℝ B) (i : EnergyIndex v T d) (u : Site) (k : ℕ)
    (hl : ∀ j : Fin r, ∀ x : Series (Fin r) (regular v.fixed),
      move L (a.eval M (X j)) (a.eval M (p.row i (((increment v u)^k) x))) = 0)
    (x : Series (Fin r) (regular v.fixed)) :
    L (a.eval M (p.row i (((increment v u)^k) x))) =
      p.evaluatedDual a M L i (((shiftMap v.fixed v.homogeneous u - 1)^k) (term 0 x)) := by
  rw [evaluatedDual_apply,← increment_embed,← sub_eq_zero,← map_sub,← map_sub,← map_sub,← map_sub]
  obtain ⟨y,hy⟩ := remainder x
  rw [hy,map_sum,map_sum,map_sum,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,map_mul]
  exact hl j (y j)

theorem kill_difference (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T) (L : Dual ℝ B)
    (i : EnergyIndex v T d) (u : Site) (k : ℕ)
    (hl : ∀ j : Fin r, ∀ x : Series (Fin r) (regular v.fixed),
      move L (a.eval M (X j)) (a.eval M (p.row i (((increment v u)^k) x))) = 0) :
    ∃ N : ℕ, ∀ x : Series (Fin r) (regular v.fixed),
      L (a.eval M (p.row i (((increment v u)^N) x))) = 0 := by
  let S := shiftMap v.fixed v.homogeneous u - 1
  let W := (p.evaluatedDual a M L i).comp (S^k)
  have hw : Letter.Packet.Controlled W :=
    Raise.controlled_pow (v := v) (p.evaluatedDual_controlled a M hT hd ho hi L i) u k
  have he (w : Site) (x : regular v.fixed) : W (LocalTest.eliminate v.estimates w x) = W x := by
    have h := congrArg L (p.site_difference a M i u k w (embed x))
    rw [p.leading_difference a M L i u k hl,p.leading_difference a M L i u k hl,
      lift_initial,Raise.kernel_zero,initial] at h
    exact h
  obtain ⟨N,hN⟩ := Raise.power_zero v u W hw he
  refine ⟨k+N,fun x => ?_⟩
  rw [pow_add,mul_apply_eq_comp,p.leading_difference a M L i u k hl]
  have h0 (n : ℕ) : term 0 (((increment v u)^n) x) = (S^n) (term 0 x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ' S,mul_apply_eq_comp,mul_apply_eq_comp]
      change term 0 (linear _ _ - ((increment v u)^n) x) = _
      rw [map_sub,term_linear,ih]
      rfl
  rw [h0]
  exact hN _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows
end
