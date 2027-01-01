module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.UpgradeRead

/-! Transfer all patterns and their uniform analytic estimate with the detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Reference Module MvPowerSeries Network
open Network.Flow (Wide Family)
open Network.Flow.Slot (Mass)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (sample)
open scoped Classical

variable {κ A E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℕ} {K : Channel c A} {b : Basis (Fin r) ℝ E}
    {P : Pattern A → MvPowerSeries (Fin r) ℝ} {q : Letters A}
    {G : Fin r → MvPowerSeries (Fin r) ℝ}
    {F : Network.Flow.Frame κ} {o : F.Tables} {η : Wide} {u : ℝ}
    {X : Family → MvPowerSeries (Fin r) ℝ}
    {a : StationaryCoordinates K b P q G}


def Registered (a : StationaryCoordinates K b P q G)
    (o : F.Tables) (X : Family → MvPowerSeries (Fin r) ℝ) (η : Wide) : Prop :=
  ∃ g : Letter.Pattern A → Table.Map F.Tone → ℝ, Cylinder.Sampled a o X η g ∧
    ∃ L ≥ (0:ℝ), ∃ B : Letter.Pattern A → ℝ, (∀ t, 0 ≤ B t) ∧
      ∀ t, Strip.Geometric (g t) (F.slice o η.width) L (B t)

theorem Registered.detector (h : Registered a o X η) :
    ∃ D, AnalyticAt ℝ D (F.slice o η.width) ∧ Flow.Joint.Arc.Reads a.drift o X η D := by
  obtain ⟨g,hg,_,_,_,_,hs⟩ := h
  exact ⟨_,hg.track (fun t => (hs t).analytic)⟩

theorem Registered.upgrade {θ : Wide} (T : Flow.Grade.Gain F o)
    (hpay : Real.log T.a ≤ θ.val - η.val) {V : Family → ℝ}
    (hv : Network.Flow.Steady F.cost F.period_pos o V)
    (h : Registered a T.sheet (T.raised X) θ) : Registered a o X η := by
  obtain ⟨g,hg,L,hL,B,hB,hs⟩ := h
  let R := T.upgrade η θ hpay
  have h₀ : R (F.slice o η.width) = F.slice T.sheet θ.width := T.upgrade_base η θ hpay hv
  refine ⟨fun t => g t ∘ R,?_,L*‖R‖,mul_nonneg hL (norm_nonneg _),B,hB,
    fun t => geometric_pull R h₀ (hs t)⟩
  intro M x hx hb hp
  exact hg M (R ∘ x) ((R.analyticAt _).comp hx) (by rw [Function.comp_apply,hb,h₀])
    (T.upgrade_sample η θ hpay hx hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
