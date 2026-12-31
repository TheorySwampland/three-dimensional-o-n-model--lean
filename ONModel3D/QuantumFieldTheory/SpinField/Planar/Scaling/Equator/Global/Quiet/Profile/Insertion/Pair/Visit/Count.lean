module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Fine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The absolute scales at the two marked sites may range over
the interior half of the visit. The price is an arbitrarily small
power of each length or its inverse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Peak Peak.Curvature Peak.Wall
open Primitive (Control Family)
open Rigid.Special.Source (visit_primitive)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (outer Ward TraceBound)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : State} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {h s d : ℝ}

variable {p C ε N : ℝ}

theorem window_count (hν : IsFreeBoundaryState betaChi ν)
    (hβ : E.β < 1) (hp : 0 < p) (hC : 0 < C) (he : 0 < ε)
    (hc : ∀ y : Sample, Sample.Valid E y → N ≤ y.depth → y.ν ≤ ε →
       Calibrated ν V X bump y (C*Sample.size E y))
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ ρ s, |s| ≤ atStep E (z i)/2 →
      |(atSample ν V X (z i) ρ).coefficient 1 s| ≤
        C*(1+exp p/p) * Sample.size E (z i) * exp (2*p*|s|) := by
  have hl : Tendsto (fun i => (z i).L) atTop atTop :=
    tendsto_atTop_mono (fun _ => min_le_left ..) ht
  let D := max 0 N
  filter_upwards [ht.eventually_ge_atTop D,(tendsto_atStep hz ht).eventually_ge_atTop (2*(D+2)),
    hv.eventually_le_const he,hv.eventually_le_const hp,
    hl.eventually (eventually_slow E.power hβ hp)] with i hd hm hr hr' hs ρ s hu
  exact coefficient_shift hν (hz i) hr' hs (le_max_left ..) hd hm hC
    (fun y hy hy' hy'' => hc y hy ((le_max_right ..).trans hy') (hy''.trans hr)) hu ρ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
