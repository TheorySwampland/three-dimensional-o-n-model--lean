module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Raw
import Mathlib.Tactic.Positivity

/-! A uniform exponential tail on the raw forward defect of
arbitrary bounded representatives. The input layers need not be the
original variations of the two reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter MeasureTheory NonGaussian Reference
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band (Tree)
open Chain.Scale.Report.Gain.Carrier (Decays advance transport)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (Slim)
open Chain.Scale.Report.Gain.Carrier.Balance (slim_layers)
open Update (Layers)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2

def Rough (ν : ProbabilityMeasure Ω) (η : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ∀ d > (0:ℝ),
  ∃ e > (0:ℝ), ∃ T > (0:ℝ),
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {q z : Letters A} {H G : Layers A}
    (hq : ∀ U x, 0 < entries q U x) (hz : ∀ U x, 0 < entries z U x)
    (hs : Update.Ring.Step ν hc q z η),
    Homogeneous z → Decays q (2*(2*k)) d 1 H → Decays z (2*k) d 1 G →
    Slim hz (2*k) e T (summed z G -
      advance hs.homogeneous hq hs.push (summed q H))

theorem rough {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), Rough ν η := by
  obtain ⟨η,hη,h⟩ := transport hν
  refine ⟨η,hη,fun k hk m d hd => ?_⟩
  obtain ⟨c,hc,C,hC,h⟩ := h k hk
  have hw := width_pos m
  let b := min c (d*(width m:ℝ)^(0+1)/2)
  have hb : 0 < b := lt_min hc (by positivity)
  refine ⟨min d b,lt_min hd hb,2*1+2*(C*(width m:ℝ)^(3*(0+1))*1),by positivity,?_⟩
  intro A _ _ _ _ K hi q z H G hq hz hs hh hf hg
  let w : ℕ → Letters A := fun i => if i = 0 then q else z
  have hw' (i : ℕ) : Homogeneous (w i) := by
    cases i
    · exact hs.homogeneous
    exact hh
  have hp (i : ℕ) : ∀ U x, 0 < entries (w i) U x := by
    cases i
    · exact hq
    exact hz
  have ht (i : ℕ) (h : i < 0+1) : K.push (w i) = w (i+1) := by
    obtain rfl : i = 0 := by omega
    exact hs.push
  obtain ⟨L,P,O,κ,δ,hδ,hP,hO,rfl⟩ := hs.reported
  have hv (n : ℕ) (hn : 4 ≤ n) : Tree.Visits ν q.toMeasure id (Meet.Terminal.rule hi) n δ := by
    intro N _
    refine ⟨fun _ => 0,fun _ => L,fun _ => P,fun x => ?_,?_⟩
    · simp only [hP.mass]
      exact tendsto_const_nhds
    exact .of_forall fun _ => hO.small n hn
  obtain ⟨u,hu,he⟩ := h (q := w) (t := 0) (f := H) hi hw' hp ht hδ hv hd hf
  have h₁ := slim_layers hz (by omega : 2 ≤ 2*k) hd hg
  have h₂ := slim_layers (hp 1) (by omega : 2 ≤ 2*k) hb hu
  rw [he] at h₂
  rw [sub_eq_add_neg]
  exact (h₁.mono (min_le_left d b) le_rfl).add (by omega)
    ((h₂.mono (min_le_right d b) le_rfl).neg (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
