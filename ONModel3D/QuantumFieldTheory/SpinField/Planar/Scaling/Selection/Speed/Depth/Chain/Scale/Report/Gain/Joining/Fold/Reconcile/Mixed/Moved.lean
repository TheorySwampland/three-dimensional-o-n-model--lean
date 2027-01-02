module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Baseline
import Mathlib.Tactic.Ring

/-! Move the whole product to the other grid to test one prediction. Return both the original and predicted terms using their moderate moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate)
open Lag.Translate (Tracks)
open Exchange.Lift (view)
open scoped Classical Topology

variable {A : Type} {S : Finset Site} {a : Site} {D V : Set Site}
    {Y Z : (↥S → A) → Direction} {k : ℕ} {L : ℝ}

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)

variable [Fintype A] {Q : Model (↥S → A)}
    {Y' Z' : (↥S → A) → Direction} {W : Set Site} {M : ℝ}

variable [Nonempty A]

structure Movement (Q : Model (↥S → A)) (k : ℕ) (M : ℝ) (a : Site) : Prop where
  strong : ∀ {Y Z}, Tracks a Y Z → Strong Q k M Y → Strong Q k M Z
  recover : ∀ {Y Z L}, Tracks a Y Z → Strong Q k L Z → Strong Q k L Y
  moderate : ∀ {Y Z}, Tracks a Y Z → Moderate Q k M Y → Moderate Q k M Z
  law : ∀ {Y Z}, Tracks a Y Z → Moderate Q k M Y →
    testNorm k 1 (Q.law Y - Q.law Z) ≤ M⁻¹

theorem Replaces.moved (h : Replaces Q k M (Mixed.moved a D) Y' Z')
    (ht : Movement Q k M a) (hv : ∀ r ∈ V, a+r ∈ S)
    (hf : Local D Y) (hg : Local D Z) (hy : Tracks a Y Y') (hz : Tracks a Z Z') :
    Replacement Q k M D V Y Z := by
  refine ⟨hf,hg,?_⟩
  intro O ho hu ha hb
  have hp := pull_tracks ho (fun r hr => hv r hr.1)
  have hw : Local (Mixed.moved a D)ᶜ (pull a O) :=
    widen (pull_local a ho) (fun _ h' => h'.2)
  have h₁ := ht.law (hp.mul hy) ha
  have h₂ := ht.law (hp.mul hz) hb
  rw [← neg_sub,map_neg_eq_map] at h₂
  have h₃ := h _ hw (ht.moderate hp hu)
  exact ((WordJet.Refine.triangle ..).trans
    (add_le_add h₁ ((WordJet.Refine.triangle ..).trans (add_le_add h₃ h₂)))).trans_eq (by ring)

variable {X : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X} {s j : ℕ}
    {x : X} {hb : Baseline U s (-(j:ℤ))} {q : Letters A} {d B : ℝ}

local notation "Q₀" => table hb S x

theorem movement (hd : 0 < d) (hB : Condition.Budget Q₀ k (exp (d*j)))
    (hk : (k+1:ℝ) ≤ exp (d*j)) (hl : 3 ≤ exp (d*j))
    (hc : Consistent U s (-(j:ℤ))) (hh : Homogeneous q)
    (he : Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := S) = Meet.Mixing.mean q S)
    (hm : Exchange.Lift.Move U s (-(j:ℤ)) x S k B (exp (-(10*d)*j))) (ha : ‖a‖ ≤ B) :
    Movement Q₀ k (exp (d*j)) a := by
  refine ⟨fun h hy => bounded_of_tracks hh he h hy,
    fun h hy => bounded_of_tracks hh he (reverse h) hy,
    fun h hy => bounded_of_tracks hh he h hy,?_⟩
  intro Y Z h hy
  exact shift hd hB hk hl hc hm ha h hy (bounded_of_tracks hh he h hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
