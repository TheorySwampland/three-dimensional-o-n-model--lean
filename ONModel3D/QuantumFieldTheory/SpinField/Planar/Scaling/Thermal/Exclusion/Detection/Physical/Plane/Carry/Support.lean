module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Scale

/-! The full retained table avoids the common ball, including
the extension by the infinite plane. The two insertions both
depend only on spins in a strictly smaller ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Critical Uniqueness
open QFTInfra.Foundation
open Recovery (location)
open Wall.Separation (Window)
open Collar (table)
open Metric (ball)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r δ : ℝ}
variable {Γ : Type*} [AddCommGroup Γ] {l : Filter ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l u} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {L : Filter (ℕ × ℕ)}

theorem transported_support (h : Realizes ν S p u Q)
    (hr : Ready Y k m) (hu : l ≤ atTop) (hδ : 0 < δ) (hm : 2*δ < Axial.far m)
    (hl : L ≤ atTop.curry l) (ht : 0 < t) (hd : 2*δ < r) (a : Γ) :
    ∀ᶠ z in L, DependsOn (transported Y k m t δ z a).source
      (table h (ball (center t) r) z.2) := by
  have hb : Tendsto (fun n => (Wall.Separation.Window.mesh h n).val *
      ((2 * ⌊δ * u n⌋₊ : ℕ) : ℝ)) atTop (𝓝 (2*δ)) := by
    refine ((size_limit h hδ.le).const_mul 2).congr fun n => ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
  have hj : Tendsto Prod.snd L atTop :=
    (tendsto_snd.mono_left (hl.trans curry_le_prod)).mono_right hu
  have hn := h.strict.tendsto_atTop.mono_left hu
  filter_upwards [transported_spec hr hn hδ hm hl t a,hj.eventually (box_small h ht hb hd)]
    with z hz hsmall
  exact hz.2.2.localize.mono hsmall

theorem kept_away (h : Realizes ν S p u Q)
    (hd : insideRadius w s < outsideRadius w s) (ht : 0 < t)
    (ht' : insideRadius w s < t) (hr : r ≤ insideRadius w s) :
    ∀ᶠ n in atTop, kept h t w s n ⊆ (table h (ball (center t) r) n)ᶜ := by
  filter_upwards [(level_limit h ht).eventually_const_lt ht'] with n hn x hx
  intro he
  let y := location (Wall.Separation.Window.mesh h n) x
  have hh : dist y (center t) < insideRadius w s := (Metric.mem_ball.mp he).trans_le hr
  have hi (i) := (dist_le_pi_dist y (center t) i).trans_lt hh
  have h₀ : |y 0| < insideRadius w s := by simpa [center,Real.dist_eq] using hi 0
  have h₁ : |y 1| < insideRadius w s := by simpa [center,Real.dist_eq] using hi 1
  have h₂ : |y 2 - t| < insideRadius w s := by simpa [center,Real.dist_eq] using hi 2
  rcases hx.1 with hw | hp
  · have hm : x ∈ rest h t w s n := ⟨.inl hw,hx.2⟩
    have hs : y 2 ≤ 0 ∨ insideRadius w s ≤ |y 0| ∨ insideRadius w s ≤ |y 1| :=
      rest_side h hd hn hm
    rcases hs with ha | ha | ha
    · linarith only [(abs_lt.mp h₂).1,ht',ha]
    · exact h₀.not_ge ha
    exact h₁.not_ge ha
  exact hx.2 (central h hd hp h₀ h₁)

theorem dominates_kept {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {h : Realizes ν S p u Q} {μ : ι → Measure Patch.Spin} (hj : Tendsto j l atTop)
    (hd : insideRadius w s < outsideRadius w s) (ht : 0 < t)
    (ht' : insideRadius w s < t) (hr : r ≤ insideRadius w s)
    (he : Dominates l (fun i => (table h (ball (center t) r) (j i))ᶜ)
      (fun _ => vacuum) μ) :
    Dominates l (kept h t w s ∘ j) (fun _ => vacuum) μ :=
  he.smaller (hj.eventually (kept_away h hd ht ht' hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
