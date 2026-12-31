module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Clear

/-! Transport the one-box probe to the full child word. The true
parameter-dependent transfer is used on both sides of the observation
identity. Only the estimate is compared with the reference transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Critical Network Network.Flow Network.Flow.Slot Filter Finset
open Network.Eliminate (low)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ u p d K : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : High.Supply κ Q Δ p d u η) {Ω : Type*} {m r n l a c : ℕ}

local notation "E" => Mass X.F u

theorem serve (f : Probe A m r n l) (Z : Tests Ω A E m)
    (M : Menu A n l X.m.Q) (hc : ‖M.J‖ ≤ K) (v : Table.Map X.F.Tone)
    (h : ‖X.arc (c-a) v - X.m.lift (c-a)‖ ≤ ((X.m.a*X.F.ratio.val^3)⁻¹)^(c-a))
    (hr : ∀ ω x, Z.read ω a x = Z.read ω c (X.arc (c-a) v x))
    (hv : ∀ ω y, ∑ w, f.marginal (Z.row ω) w * M.probe w y = Z.read ω a (M.J y)) :
    Served X.m Z r K a c := by
  refine ⟨f.lift M,X.arc (c-a) v,hc,h,hr,fun ω y => ?_⟩
  rw [← hr]
  exact f.observe M _ _ (hv ω) y

theorem serve_near (N : ℕ) :
    ∀ᶠ v in 𝓝 X.base, ∀ a c : ℕ, c ≤ N →
      ∀ (f : Probe A m r n l) (Z : Tests Ω A E m) (M : Menu A n l X.m.Q),
      ‖M.J‖ ≤ K →
      (∀ ω x, Z.read ω a x = Z.read ω c (X.arc (c-a) v x)) →
      (∀ ω y, ∑ w, f.marginal (Z.row ω) w * M.probe w y = Z.read ω a (M.J y)) →
      Served X.m Z r K a c := by
  filter_upwards [X.close N] with v hv a c hc f Z M hM hr ht
  exact serve X f Z M hM v (hv _ ((Nat.sub_le _ _).trans hc)) hr ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
