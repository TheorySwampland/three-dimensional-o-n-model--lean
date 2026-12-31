module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Admissible
import Mathlib.Tactic.Positivity

/-! One physical step gives a uniform exponential bound on the raw
difference, before removing the constant and the translation differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert positive)
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Tier (Slim)
open Feedback (summed)
open Spin.Drive (Calibrated)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem slim_raw (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ∀ d > (0:ℝ), ∀ D > (0:ℝ),
    ∃ e > (0:ℝ), ∃ T > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      {p p' q q' : Letters A} {f f' g g' : ∀ r, Word A r → ℝ}
      {κ δ : ℝ} {I L : ℕ} {P : Sensor A 0 L} {O : Sensor A 0 (Tree.combine m L)},
      2*k ≤ I → δ ≤ δ₀ → Reported ν q P κ δ → Reported ν q' O κ δ →
      O = Tier.coarse (Tree.grouped P m) (Meet.Terminal.rule hc 0) →
      ∀ (_hp : Calibrated β κ I d D p f) (_hp' : Calibrated β κ I d D p' f')
        (hq : Calibrated β κ I d D q g) (hq' : Calibrated β κ I d D q' g')
        (hκ : 0 < κ) (ht : K.push q = q'),
      Slim (positive hq'.lower hκ) (2*k) e T
        (summed q' (Relative.variation p' q' f' g') -
          advance hq.homogeneous (positive hq.lower hκ) ht
            (summed q (Relative.variation p q f g))) := by
  obtain ⟨δ₀,hδ₀,htrans⟩ := transport hν
  refine ⟨δ₀,hδ₀,fun k hk m d hd D hD => ?_⟩
  obtain ⟨c,hc₀,C,hC,htrans⟩ := htrans k hk
  have hw := width_pos m
  let b := min c (d*(width m:ℝ)^(0+1)/2)
  have hb : 0 < b := lt_min hc₀ (by positivity)
  refine ⟨min d b,lt_min hd hb,2*(2*D+D)+2*(C*(width m:ℝ)^(3*(0+1))*(2*D+D)),
    by positivity,?_⟩
  intro A _ _ _ _ β K hc p p' q q' f f' g g' κ δ I L P O hI hδ hP hO ho hp hp' hq hq' hκ ht
  let w : ℕ → Letters A := fun i => if i = 0 then q else q'
  have hh (i : ℕ) : Homogeneous (w i) := by
    cases i
    · exact hq.homogeneous
    · exact hq'.homogeneous
  have hw' (i : ℕ) : ∀ V x, 0 < entries (w i) V x := by
    cases i
    · exact hP.entries_pos
    · exact hO.entries_pos
  have hs (i : ℕ) (hi : i < 0+1) : K.push (w i) = w (i+1) := by
    obtain rfl : i = 0 := by omega
    exact ht
  have hv (n : ℕ) (hn : 4 ≤ n) :
      Tree.Visits ν q.toMeasure id (Meet.Terminal.rule hc) n δ := by
    intro N _
    refine ⟨fun _ => 0,fun _ => L,fun _ => P,fun x => ?_,?_⟩
    · simp only [hP.mass]
      exact tendsto_const_nhds
    · subst O
      exact .of_forall fun _ => hO.small n hn
  have hf := Tier.variation_decays (positive hp.lower hκ) hP.entries_pos (by omega : 0 < 2*I)
    hp.calibrated.decays hq.calibrated.decays
  have hf' := Tier.variation_decays (positive hp'.lower hκ) hO.entries_pos (by omega : 0 < 2*I)
    hp'.calibrated.decays hq'.calibrated.decays
  obtain ⟨u,hu,he⟩ := htrans (q := w) (t := 0) (f := Relative.variation p q f g)
    hc hh hw' hs hδ hv hd (hf.mono (by omega) le_rfl le_rfl)
  have h₁ := slim_layers hO.entries_pos (by omega : 2 ≤ 2*k) hd (hf'.mono (by omega) le_rfl le_rfl)
  have h₂ := slim_layers (hw' 1) (by omega : 2 ≤ 2*k) hb hu
  rw [he] at h₂
  rw [sub_eq_add_neg]
  exact (h₁.mono (min_le_left d b) le_rfl).add (by omega)
    ((h₂.mono (min_le_right d b) le_rfl).neg (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
