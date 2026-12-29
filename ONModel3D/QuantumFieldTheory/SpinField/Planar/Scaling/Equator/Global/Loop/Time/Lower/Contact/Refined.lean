module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact

/-! The positive and negative readings may be compared on a single
physical refinement of the scale, box and bit mesh. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {P Q X Y : VonNeumannAlgebra H}
  {l : Filter ℕ} {V : Filter Light.Index} [V.NeBot] {A C B : Light.Patch} {K : ℝ}

/-- The original measured charge bound holds at every chosen refinement.
Both physical estimates must be taken on that same refinement. -/
theorem charge_of_refinement (hV : V ≤ Light.mesh l) (hΩ : ‖Ω‖ = 1)
    (hp : Approximable P) (hx : Approximable X) (hy : Approximable Y)
    (hpy : Apart P Y) (hqx : Apart (join P Y) X) (hf : Light.Fitted l A C B)
    (hs : Light.Strong V (Light.Patch.joint A B) Ω X (join P Y))
    (hfin : FiniteInfo Ω X P)
    (hu : ∀ y : ℝ, mutualInfo Ω X P < y → ∀ᶠ u in V, Light.Patch.cost A C u < y)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ n in atTop,
      Light.reading (Plane.record n ∅) (A i n) (C i n) (B i n) ≤ K+ε) :
    chargeAt Ω P (join P Y) X ≤ ENNReal.ofReal K := by
  apply hfin.charge_le_of_matrix hΩ hp hx hy hpy hqx
  intro T hT hTX
  apply ENNReal.ofReal_mono
  by_contra! hn
  let δ := (mutualInfo Ω T (join P Y) - mutualInfo Ω X P - K)/4
  have hδ : 0 < δ := by unfold δ; linarith only [hn]
  have ha := hs.factor (Light.Patch.positive _ _) (Light.Patch.normalized _ _) hΩ hqx.symm
    hT hTX (sub_lt_self _ hδ)
  have hb := hu _ (lt_add_of_pos_right _ hδ)
  obtain ⟨_,ha',hb',hc'⟩ := (ha.and (hb.and ((hf.approx he δ hδ).filter_mono hV))).exists
  change mutualInfo Ω T (join P Y) - δ < Light.Patch.cost A B _ at ha'
  unfold δ at ha' hb' hc'
  linarith only [ha',hb',hc',hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
