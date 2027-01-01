module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Strip

/-! Convert the untouched exterior product to a finite letter sum, leaving the target observable inside its own field integral. -/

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

include hz hl a

theorem exterior_mean (h : T.zone ⊆ Z)
    (hp : ∀ i, p.factor i = Precision.Chart.price T t i.val)
    (D : Finset ↥Z) (ω : Field 2) :
    (∏ z ∈ Dᶜ, factor P ρ.kernel p hz z ω) =
      (Law.array (fun z : ↥T.zone => (daughters P a hl hz).read ω z.val)).mean
        (fun w => ∏ z, priceAt T t (retained T D) z (w z)) := by
  let q := (daughters P a hl hz).read ω
  let f := fun i => (q i).mean (Precision.Chart.price T t i)
  have hf : ∀ i ∉ T.zone, f i = 1 := by
    intro i hi
    have he : Precision.Chart.price T t i = fun _ => 1 := by
      funext w
      simp [Precision.Chart.price,T.off i hi]
    dsimp only [f]
    rw [he,Law.mean_const]
  rw [Law.array_factor]
  refine Eq.trans ?_ ((price_set h D f hf).trans ?_)
  · refine prod_congr rfl fun i _ => ?_
    rw [factor_word P a hl hz,hp]
  refine prod_congr rfl fun z _ => ?_
  by_cases he : z.val ∈ retained T D
  · rw [ite_eq_left he]
    exact congrArg (q z.val).mean (funext fun _ => (ite_eq_left he).symm)
  rw [ite_eq_right he,show priceAt T t (retained T D) z = fun _ => 1 from
    funext fun _ => ite_eq_right he,Law.mean_const]

theorem exterior_sum (h : T.zone ⊆ Z) (ht : Positive T t)
    (hp : ∀ i, p.factor i = Precision.Chart.price T t i.val)
    (D : Finset ↥Z) {v : Field 2 → ℝ} (hv : Integrable v μ.toMeasure) :
    ((∫ ω, (∏ z ∈ Dᶜ, factor P ρ.kernel p hz z ω) * v ω ∂μ.toMeasure : ℝ) : ℂ) =
      ∑ w, (signedMass (daughters P a hl hz) μ T.zone v w:ℂ) * sheet T t (retained T D) w := by
  simp_rw [exterior_mean P a hl hz h hp D]
  rw [signed_trial _ hv,Complex.ofReal_sum]
  exact sum_congr rfl fun w _ => by
    rw [Complex.ofReal_mul,strip_value (W := retained T D) ht sdiff_subset w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
