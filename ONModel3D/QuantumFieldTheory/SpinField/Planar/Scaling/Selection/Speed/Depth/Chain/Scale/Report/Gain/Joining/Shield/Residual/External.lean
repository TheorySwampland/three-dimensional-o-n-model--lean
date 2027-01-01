module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Response

/-! Evaluate each selected word against the full probe. Deleting a local price does not change the letter table used for that probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset MeasureTheory Reference Carrier Critical
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open Translation.Attach (sheet)
open Shield.Zoom (signedMass signed_trial)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {Z : Finset Site} {p : Experiment.PricesAt B m Z}
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (a : Balance.Track B ρ J b G) (hl : L.Separate)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)

open Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Activation.Record (Reading atoms spread)
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ} {η θ : Wide} {C : ℝ}
    {M : Activation.Record F W η θ C T.zone} {sites : W → Finset Site}
    {hs : Measurable sites} {R : Reading W}
    {ξ : ∀ Y : Finset Site, (↥Y → Word B m) → N W}

include a hl in
theorem exterior_reading (h : T.zone ⊆ Z) (ht : Positive T t)
    (hp : ∀ i, p.factor i = Precision.Chart.price T t i.val)
    (D : Finset ↥Z) {v : Field 2 → ℝ} (hv : Integrable v μ.toMeasure)
    (he : ∀ Y, ∀ hY : Y ⊆ retained T D, ∀ x, N.eval _ (ξ Y x) (R θ 0) =
      ∫ ω, (∏ z : ↥Y, (daughterLaw ρ.kernel (fixedRows P L ρ.kernel ω) (Cut.neutral L)
        ⟨(k+1,z.val),hz _ (h (mem_sdiff.mp (hY z.property)).1)⟩).mass (x z)) * v ω ∂μ.toMeasure)
    (ha : M.Account (atoms T 1 (retained T D) (spread T ξ) t) sites hs R t) :
    ((∫ ω, (∏ z ∈ Dᶜ, factor P ρ.kernel p hz z ω) * v ω ∂μ.toMeasure : ℝ) : ℂ) =
      Translation.Reversal.evaluate (t:ℂ)
        (M.readPanel (atoms T 1 (retained T D) (spread T ξ) t) sites hs R t) T.zone := by
  refine (exterior_sum P μ a hl hz h ht hp D hv).trans ?_
  refine Activation.Record.response T ξ _ M sites hs R sdiff_subset ?_ ?_ ha
  · intro i x
    by_cases hi : i ∈ T.zone
    · exact (ht i hi x).1
    rw [T.off i hi,Complex.zero_im]
  intro Y hY x
  rw [projected_mass P μ a hl hz hv h (hY.trans sdiff_subset)]
  exact he Y hY x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
