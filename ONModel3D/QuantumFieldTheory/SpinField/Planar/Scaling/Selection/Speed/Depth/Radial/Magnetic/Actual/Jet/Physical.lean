module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Engine
import Mathlib.Tactic.Positivity

/-! The measured calibrated seed supplies the same solution maps
for every choice of the two moment budgets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter MeasureTheory Reference Critical NonGaussian
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement chain)
open Meet.Green (discount)
open Selection.Letter.Packet.Field (Model)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m N : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2} {Δ : ℝ}
    {v : Model Q Δ m A} {q : ℕ → Letters A} {Y : Measurement I ν v.K v.U.letter q}
    {l : Filter ℕ} {a R S : ℕ → ℕ} {B κ : ℝ}
    {M₀ : ℕ → (I → ℝ) →L[ℝ] I → ℝ} {U₀ : (I → ℝ) →ₗ[ℝ] Hilbert v.q}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {hc : Meet.Mixing.Interior v.K} {hκ : 0 < κ} {hq : ∀ s j, Lower (chain q (a s) j) κ}
    {E : Detector A X} {hN : E.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

theorem engine (hν : IsFreeBoundaryState betaChi ν)
    (w : Physical.Seed Y B l R M₀ U₀ hc hκ hq E hN hs)
    (hh : ∀ s i, Homogeneous (chain q (a s) i)) (hw : w.Stable hh) :
    ∃ W r, Engine l R v.U.letter hc hκ hq hh E hN hs W r := by
  let W : Solvers (fun s => chain q (a s)) S X :=
    fun s z b x => (w.field s z b x,w.law s z b x)
  refine ⟨W,w.inverse.t,w.inverse.rate,Physical.respects v,?_,?_⟩
  · filter_upwards [w.genuine] with s hg
    exact hg.symmetric hν
  intro k j hk hj
  obtain ⟨p,_,d₀,hd₀,γ₀,hγ₀,h⟩ := hw k j hk hj
  refine ⟨max 2 p,le_max_left _ _,d₀,hd₀,γ₀,hγ₀,?_⟩
  intro d hd hdd γ hγ t ht
  obtain ⟨C₁,h₁,C₂,h₂,C₃,h₃,h⟩ := h d hd hdd γ hγ t ht
  refine ⟨C₁,h₁,C₂,h₂,C₃,h₃,?_⟩
  filter_upwards [w.genuine,h] with s hg hh'
  obtain ⟨hstep,hh'⟩ := hh'
  refine ⟨hstep,?_⟩
  intro τ e z b x hτ he hz hb hx
  have h₀ (i : ℕ) (hi : i ≤ 2*R s) :
      Admissible v.U.letter (chain q (a s) i) p e (τ*discount γ (i-R s)) (z i) :=
    ⟨(hz _ hi).decays.mono (le_max_right _ _) le_rfl le_rfl,(hz _ hi).carry,(hz _ hi).mean⟩
  have he₀ : 0 < e := lt_of_lt_of_le (by positivity) he
  exact ⟨hh' hτ he h₀ hb hx,fun i hi =>
    ⟨w.invariant hν hg (hh s) hstep (le_max_left _ _) he₀ hz b x i hi,
     w.centered hν hg (hh s) hstep (le_max_left _ _) he₀ hz b x i hi⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
