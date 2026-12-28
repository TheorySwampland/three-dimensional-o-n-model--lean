module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Raw
import Mathlib.Tactic.Linarith

/-! Uniformity in the rectangular record. Its cardinality changes only
the starting threshold, leaving the rate and all exponents unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Filter StatisticalMechanics Scale
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : State} {α C : ℝ} {J : ℕ} {d : Rate}

def Reserve.raw (a : Reserve α J) (hν : IsFreeBoundaryState betaChi ν)
    (C : ℝ) (d : Rate) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {c : Site} {D : Finset Site}
    (t : Grid ν R N) (g : Gap c R D),
    t.Matches a C i → 1/g.width ≤ N^t.β → N^(4*d.p) ≤ R → t.estimate g hν d.C d.α

theorem lattice (ht : Current.BoundedTwist) (h : Growth ν α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (hp : 1/(d.p:ℝ) ≤ a.γ) (hu : 26*a.β ≤ d.α)
    (htr : a.transits ν (Bridge.exponent d.p 4)) (hsub : a.raw h.free C d)
    (m : ℕ) :
    ∃ z : ℝ, ∀ (R : ℕ) (c : Site) (T : Finset (Site × Site)), T.card ≤ m →
      Plans h.free 3 4 2 (Budget.raise d z) c R (T.biUnion rect) := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp
    ((prepare ht h a hh hf _ m htr).and (hsub.and (eventually_ge_atTop ((m:ℝ)+343))))
  refine ⟨z,?_⟩
  intro R c T hT g i he hr
  have hw := a.bound he g.width_pos (show 1/((Budget.raise d z).p:ℝ) ≤ a.γ from hp)
  obtain ⟨hv,hs,hl⟩ := hz (ratio R i) ((le_max_right d.H z).trans he.large)
  obtain ⟨t,hm,hg,ha⟩ := hv (i := i) g g T hT rfl hw le_rfl le_rfl
  refine ⟨t.Ω (t.U g (T.biUnion rect)),inferInstance,
    t.design g h.free hg ?_ T rfl hT hl ?_ (hs t g hm hg hr)⟩
  · change 12*t.β ≤ d.α
    rw [hm.clearance]
    linarith only [hu,a.pos]
  exact ((eventually_ge_atTop (move c (box (4*R)))).mono ha).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
