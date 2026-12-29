module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Word

/-! The formal law of the actual packet is invariant under every
single-site conditional operator of the transported root potential. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical MvPowerSeries Reference.Action Reference.Action.Series
open Letter (step step_zero)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Letter.Center (Poisson reading)
open Letter.Center.Test (green poisson erased commute)
open Meet.Restart.Layer (average unitTest eliminate_mean)
open Reference.LocalTest (regular weight_root root_equation same_gradient rootCoordinate_origin eliminate reverse)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

theorem posterior_agreement :
    Reference.LocalTest.Agreement s.dynamics.b (s.dynamics.T s.dynamics.potential)
      (weight_root v.estimates s.dynamics.potential s.dynamics.initial v.homogeneous) := by
  have h := step_zero s.dynamics.graph.zero
  have hz : term 0 (change (step s.dynamics.F) s.dynamics.potential) = 0 :=
    (change_initial h _).trans s.dynamics.initial
  refine (s.dynamics.posterior _ s.dynamics.initial).with_roots v.interior h
    s.dynamics.center s.dynamics.right s.dynamics.left (g0 := hz) fun i => ?_
  obtain ⟨B,hB,hr⟩ := root_equation v.screen v.homogeneous s.dynamics.posterior _ s.dynamics.initial i
  refine ⟨B,hB,fun x => ?_⟩
  rw [same_gradient v.estimates v.homogeneous hz
    (rootCoordinate_origin v.homogeneous s.dynamics.T s.dynamics.initial) i
    (s.dynamics.root_gradient i)]
  exact hr x

theorem reading_single_site (i : Site) (x : Series (Fin r) (regular v.fixed)) :
    reading s.dynamics.Q (lift ((weight_root v.estimates s.dynamics.potential
      s.dynamics.initial v.homogeneous i).gamma i) x) = reading s.dynamics.Q x := by
  let u := weight_root v.estimates s.dynamics.potential s.dynamics.initial v.homogeneous
  let T := s.dynamics.T s.dynamics.potential
  have hT : T 0 = reverse v.estimates := (s.dynamics.posterior _ s.dynamics.initial).approaches.start
  obtain ⟨hc,_⟩ := (posterior_agreement s).posterior v.interior v.dimension
  have hp : Poisson (T 0) (green v.estimates) (average v.fixed) (unitTest v.estimates) := by
    rw [hT]
    exact poisson v.estimates
  have hb := s.dynamics.center
  have he := s.dynamics.graph.zero
  have hi := s.dynamics.right
  have hs (z : regular v.fixed) (hz : eliminate v.estimates 0 z = 0) :
      eliminate v.estimates 0 (reverse v.estimates z) = 0 := by
    rw [← hT,← (u 0).gamma_zero 0]
    exact Letter.Center.stable hc hb (by rw [(u 0).gamma_zero]; exact hz)
  let R := hc.system (step_zero he) hb hi (s.dynamics.law.reverse he hb hi)
  have hr : Letter.Center.Resolves R := by
    refine hp.resolves hc he hb hi s.dynamics.law ?_ ?_ ?_
    · intro z
      rw [(u 0).gamma_zero]
      exact eliminate_mean v.estimates 0 z
    · rw [hT]
      exact commute v.estimates
    · rw [(u 0).gamma_zero]
      exact erased v.estimates hs
  have h := hr.vanish he s.dynamics.graph.flat i _ (R.centered i x)
  change reading s.dynamics.Q (x - lift ((u i).gamma i) x) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
