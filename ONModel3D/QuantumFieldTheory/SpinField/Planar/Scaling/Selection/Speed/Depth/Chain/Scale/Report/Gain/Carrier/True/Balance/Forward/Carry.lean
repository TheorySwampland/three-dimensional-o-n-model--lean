module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Raw
import Mathlib.Tactic.Positivity

/-! Transport the assumed input shift through exactly one physical block update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω}

theorem carry_one (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ∀ b > (0:ℝ),
    ∃ e > (0:ℝ), ∃ T > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      {q q' : Letters A} {κ δ D : ℝ} {L : ℕ} {P : Sensor A 0 L} {O : Sensor A 0 (Tree.combine m L)},
      δ ≤ δ₀ → Reported ν q P κ δ → Reported ν q' O κ δ →
      O = Tier.coarse (Tree.grouped P m) (Meet.Terminal.rule hc 0) →
      ∀ (hh : Homogeneous q) (hh' : Homogeneous q') (hq : ∀ S x, 0 < entries q S x)
        (ht : K.push q = q') (F : Hilbert q),
      Couple.Shifts hh (2*(2*k)) b D F →
      Couple.Shifts hh' (2*k) e (T*D) (advance hh hq ht F) := by
  obtain ⟨δ₀,hδ₀,hcarry⟩ := Couple.Shifts.carry hν
  refine ⟨δ₀,hδ₀,fun k hk m b hb => ?_⟩
  obtain ⟨c,hc₀,C,hC,hcarry⟩ := hcarry k hk
  have hw := width_pos m
  refine ⟨min c (b*(width m:ℝ)^(0+1)/2),lt_min hc₀ (by positivity),
    C*(width m:ℝ)^(3*(0+1)),by positivity,?_⟩
  intro A _ _ _ _ K hc q q' κ δ D L P O hδ hP hO ho hh hh' hq ht F hF
  let w : ℕ → Letters A := fun i => if i = 0 then q else q'
  have h (i : ℕ) : Homogeneous (w i) := by
    cases i
    · exact hh
    · exact hh'
  have hw' (i : ℕ) : ∀ V x, 0 < entries (w i) V x := by
    cases i
    · exact hq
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
  exact hcarry (q := w) (t := 0) (F := F) hc h hw' hs hδ hv hb hF

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
