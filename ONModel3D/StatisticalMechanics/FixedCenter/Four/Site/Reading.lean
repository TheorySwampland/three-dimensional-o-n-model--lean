module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Step
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantBound

/-! Pass between an adapted set of readings on configurations and its
section on projected tables. No particular scan order is assumed. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open Moderate
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Sweep (Table first second outer lift Knows known_lift spinProj_lift_outer
  continuous_lift)

variable {N : ℕ+} {a b : Fin N} {I : Type} {R : (I → Spin N) → Finset I}
  (hab : a ≠ b)

theorem read_outer (hR : Adapted a b R) (σ : I → Spin N) :
    R (lift hab (outer a b σ)) = R σ :=
  hR σ _ fun i _ => (spinProj_lift_outer hab σ i).symm

theorem knows_outer (hR : Adapted a b R) {X : Type} {f : Table I (Residual a b) → X}
    (hf : Knows (fun z => R (lift hab z)) f) (σ τ : I → Spin N)
    (hst : ∀ i ∈ R σ, spinProj a b (σ i) = spinProj a b (τ i)) :
    f (outer a b τ) = f (outer a b σ) := by
  refine (hf _ _ fun v hv k => ?_).symm
  simp only [read_outer hab hR] at hv
  exact congrArg (fun u : Disc a b => u.val k) (hst v hv)

theorem lift_look [Fintype I] [DecidableEq I] (hR : Adapted a b R)
    (H F : (I → Spin N) → ℝ) (σ : I → Spin N) :
    look hab H F (R (lift hab (outer a b σ))) (lift hab (outer a b σ)) =
      look hab H F (R σ) σ := by
  rw [read_outer hab hR]
  exact known_lift hab (Record.known_look hab) σ

theorem measurable_lift_look [Fintype I] [DecidableEq I] (hl : Record.Levels R)
    {H F : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F) :
    Measurable (fun z => look hab H F (R (lift hab z)) (lift hab z)) :=
  (Record.measurable_adapted_look hab hH hF hl).comp (continuous_lift hab).measurable

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T)
  {S : (Vertex T → Spin N) → Finset (Vertex T)}

theorem measurable_first (hl : Record.Levels S) :
    Measurable fun z => first β p s h x hab (S (lift hab z)) (lift hab z) :=
  measurable_lift_look hab hl (Moderate.Site.continuous_pendant β p s h)
    (Sweep.continuous_axis (Sum.inr x) a)

theorem measurable_second (c : Fin N) (hl : Record.Levels S) :
    Measurable fun z => second c β p s h x hab (S (lift hab z)) (lift hab z) :=
  measurable_lift_look hab hl (Moderate.Site.continuous_pendant β p s h)
    (F := fun σ => (σ (.inr x)).val a * (σ (.inr x)).val c)
    ((Sweep.continuous_axis (Sum.inr x) a).mul (Sweep.continuous_axis (Sum.inr x) c))

theorem measurable_harmonic (hl : Record.Levels S) :
    Measurable fun z => harmonic β p s h x hab (S (lift hab z)) (lift hab z) :=
  measurable_lift_look hab hl (Moderate.Site.continuous_pendant β p s h)
    (F := fun σ => (σ (.inr x)).val a ^ 2 - (σ (.inr x)).val b ^ 2)
    (((Sweep.continuous_axis (Sum.inr x) a).pow 2).sub ((Sweep.continuous_axis (Sum.inr x) b).pow 2))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
