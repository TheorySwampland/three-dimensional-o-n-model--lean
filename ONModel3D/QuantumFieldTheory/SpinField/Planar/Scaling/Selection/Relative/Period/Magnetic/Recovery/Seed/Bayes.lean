module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Condition

/-! Bayes elimination for a stationary cylinder with an arbitrary formal test on the fine lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Letter.Period.Mark
open Letter (step_zero)
open Letter.Center (Poisson)
open Letter.Center.Test (green poisson erased commute)
open Meet.Restart.Layer (eliminate_mean)
open LocalTest (weight_root eliminate label reverse)

local notation "T₀" => s.dynamics.T s.dynamics.potential
local notation "D₀" => reading s.dynamics.Q
local notation "A₀" => label (hk := v.fixed)

def observe (t : Letter.Pattern A) (x : Test) :=
  a.eval M (D₀ (linear ((A₀).mark t.1 t.2) x))

theorem changed (x : Test) (L : Dual ℝ B) :
    Slice.read (a.eval M) M L (change s.dynamics.b x) = Slice.read (a.eval M) M L x := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro f
  rw [map_sub,Slice.dual (a.eval M) (a.eval_tail M),Slice.dual (a.eval M) (a.eval_tail M),
    evaluate_change s.dynamics.center]
  have he := s.dynamics.graph.zero
  have ht : a.eval M (subst (Letter.step s.dynamics.F) (subst s.dynamics.b (evaluate f x))) =
      a.eval M (subst s.dynamics.b (evaluate f x)) :=
    atRoot_step a.experiment.zero he a.centered a.conjugacy M _
  rw [← ht,undo (step_zero he) s.dynamics.center s.dynamics.right,sub_self]

theorem under (t : Letter.Pattern A) (x : Test) :
    observe a M t (change s.dynamics.b x) = observe a M t x := by
  rw [observe,observe,← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,read_formula a M,read_formula a M,sub_eq_zero]
  exact sum_congr rfl fun _ _ => by rw [Slice.read_linear,Slice.read_linear,changed]

set_option maxHeartbeats 1400000 in
theorem joint (t : Letter.Pattern A) (x : Test) :
    D₀ (((A₀).events (Fin r)).pull v.K t.1 t.2 x) =
      subst (Letter.step s.dynamics.F) (D₀ (linear ((A₀).mark t.1 t.2)
        (backward s.dynamics.b T₀ x))) := by
  let u := weight_root v.estimates s.dynamics.potential s.dynamics.initial v.homogeneous
  let T := s.dynamics.T s.dynamics.potential
  have hT : T 0 = reverse v.estimates := (s.dynamics.posterior _ s.dynamics.initial).approaches.start
  obtain ⟨hc,hx⟩ := (posterior_agreement s).posterior v.interior v.dimension
  have hp : Poisson (T 0) (green v.estimates) (Meet.Restart.Layer.average v.fixed) (unitTest v.estimates) := by
    rw [hT]
    exact poisson v.estimates
  have hb := s.dynamics.center
  have he := s.dynamics.graph.zero
  have hi := s.dynamics.right
  have hs (z : regular v.fixed) (hz : eliminate v.estimates 0 z = 0) :
      eliminate v.estimates 0 (reverse v.estimates z) = 0 := by
    rw [← hT,← (u 0).gamma_zero 0]
    exact Letter.Center.stable hc hb (by rw [(u 0).gamma_zero]; exact hz)
  let sys := hc.system (step_zero he) hb hi (s.dynamics.law.reverse he hb hi)
  have hr : Letter.Center.Resolves sys := by
    refine hp.resolves hc he hb hi s.dynamics.law ?_ ?_ ?_
    · intro z
      rw [(u 0).gamma_zero]
      exact eliminate_mean v.estimates 0 z
    · rw [hT]
      exact commute v.estimates
    · rw [(u 0).gamma_zero]
      exact erased v.estimates hs
  have h := hx.bayes hc (step_zero he) hb hi (s.dynamics.law.reverse he hb hi)
  exact h.joint he s.dynamics.graph.flat (hr.decays he s.dynamics.graph.flat) t.1 t.2 x

theorem pull (t : Letter.Pattern A) (x : Test) :
    observe a M t (Selection.Return.Local.posterior s x) =
      ∑ y, a.eval M (C ((v.K.block t.1 y).mass t.2)) *
        observe a M ⟨v.K.support t.1,y⟩ x := by
  have hj := congrArg (a.eval M) (joint (s := s) t x)
  have ht (p : R) : a.eval M (subst (Letter.step s.dynamics.F) p) = a.eval M p :=
    atRoot_step a.experiment.zero s.dynamics.graph.zero a.centered a.conjugacy M _
  rw [ht] at hj
  rw [← under,observe]
  change a.eval M (D₀ (linear ((A₀).mark t.1 t.2) (backward s.dynamics.b T₀ x))) = _
  rw [← hj,Letter.Reverse.Events.pull_apply,map_sum,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul,smul_eq_mul,map_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
