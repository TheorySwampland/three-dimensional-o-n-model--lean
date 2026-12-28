module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Result

/-! Any weak contact sequence contradicts the moment lower bound.
One fixed continuous compactly supported function suffices, without
a separate tail assumption on the normalized kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Axis QFTInfra.Foundation
open IntegerCharge.Growth.History (State)
open Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {u : ℕ → ℕ}

@[expose] def Dirac (ν : State) (u : ℕ → ℕ) : Prop :=
  ∀ f : Point 2 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (∑' x : Site, Charge.kernel ν x * f (point (u n) x)) /
      Charge.mass ν (2^(u n))) atTop (𝓝 (f 0))

theorem Dirac.zero (hν : IsFreeBoundaryState betaChi ν) (h : Dirac ν u) :
    Tendsto (fun n => secondMoment ν (u n)) atTop (𝓝 0) := by
  let f (x : Point 2) := max 0 (1-‖x‖^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Point 2) 1) fun x hx => ?_
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact max_eq_left (sub_nonpos.mpr (one_le_pow₀ (le_of_not_ge hx)))
  have he := (h f hf hc).const_sub 1
  rw [show f 0 = 1 by simp [f],sub_self] at he
  refine he.congr fun n => ?_
  change 1 - ((∑' x : Site, Charge.kernel ν x * max 0 (1-‖point (u n) x‖^2)) /
    Charge.mass ν (2^(u n))) = secondMoment ν (u n)
  rw [moment_complement hν,sub_sub_cancel]

theorem Bounds.no_dirac (h : Bounds ν) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) : ¬ Dirac ν u := by
  intro he
  obtain ⟨b,hb,hh⟩ := h.moment
  obtain ⟨n,hn,hn'⟩ := ((hu.eventually hh).and ((he.zero hν).eventually_lt_const hb)).exists
  exact hn'.not_ge hn

theorem dirac_iff (hν : IsFreeBoundaryState betaChi ν) :
    (∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ Dirac ν u) ↔ ¬ Bounds ν := by
  constructor
  · rintro ⟨u,hu,h⟩ hb
    exact hb.no_dirac hν hu h
  · intro hn
    obtain ⟨u,h⟩ := not_not.mp (mt (bounds_iff hν).mpr hn)
    exact ⟨u,h.increasing.tendsto_atTop,h.limit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
