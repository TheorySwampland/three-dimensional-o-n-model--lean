module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Buffer.Bound

/-! Use the joint ancestor estimate at the full price and the singleton comparison at unit price on each selected shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Reference (Reader)
open Recovery.Layer.Band.Tree (child)
open Frontier.Letter.Physical
open Experiment.Reading (regroup)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset
open Frontier.Letter
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Physical.Stationary (mean)
open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Buffered bandRing)
open scoped Classical

attribute [local instance 2000] indexDecidable stopDecidable

local notation "Φ" => Field 2

variable {B : Type} [Fintype B] [Nonempty B] {m n : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {Δ : ℝ}
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {Q : FieldLaw 2}
    {d : I → ℕ} {p : I → Spot}
    {δ : Position d → Spacing} {k u₁ : Position d → ℕ} {v : Position d → Site}

open Filter StatisticalMechanics NonGaussian Carrier
open Stationary.Measured (request slack allowance allowance_pos)
open Real (exp)
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} {X : Ω → L.Index → B}
    {t χ V P₁ θ : ℝ} {Y : ∀ i, Ω → ↥(shell (u₁ i) (v i)) → B}

set_option maxHeartbeats 1200000 in
theorem Layout.buffer_combined [Fintype I]
    (a : Layout A s (fun z : Position d => (p z.1).x) δ k u₁ v)
    (hq : Radial.System Q Δ)
    (h₀ : Precision.Circuit.Prune.Nest.Admitted (normalizedLaw Q) t (request P₁ χ))
    (ht : 100 ≤ t) (hw : Buffered p d t)
    (hR : ∀ z, (δ z).val = 10*Depth.Radial.Magnetic.Word.Restore.Product.reach p d t z)
    (hi : Stationary.Interior A n) (hd : ∀ j z, L.down j z = child m z)
    (hW : Meet.Restart.Tight W₀)
    (he : ∀ z ∈ box n, ∀ ω, (regroup P m).read ω z = W₀.sensor.read ω z)
    (hχ : 0 < χ) (hχ' : χ ≤ 1) (hθ : 0 < θ) (hP : 0 < P₁)
    (hθ' : 3*θ ≤ exp (-t)) (hV : 0 ≤ V)
    (hy : ∀ x i w, X x (a.slot ⟨i,w⟩).val = Y i x w)
    (hfull : Meter ν₀ X P (normalizedLaw Q) H A (allowance θ) χ V
      (slack P₁ t (Fintype.card (Position d))))
    (hloc : ∀ i, Meter ν₀ X P (normalizedLaw Q) H (a.only i) (allowance θ) χ 1 θ)
    (S : Finset (Position d)) (hS : S.Nonempty)
    (f : ∀ i, (↥(shell (u₁ i) (v i)) → B) → ℝ)
    (hf : ∀ i, Measurable (a.sample P H i (f i)))
    (hr : ∀ i ∈ S, ∀ y, f i y ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i ∈ S, (∫ x, f i (Y i x) ∂ν₀) ≤ θ) :
    (∫ x, ∏ i ∈ S, f i (Y i x) ∂ν₀) ≤ exp V * (t^(-P₁))^S.card := by
  have hv := a.buffer_bound hq h₀ ht hw hR hi hd hW he S f hf hr
    (fun i h => (a.point (Y := Y) i (fun x w => hy x i w) (hloc i) hχ hχ' hθ
      (f i) (hr i h) (hs i h)).trans hθ')
  have hm := hfull (fun y => ∏ i ∈ S, f i (fun w => y (a.slot ⟨i,w⟩))) (fun y =>
    ⟨prod_nonneg (fun i h => (hr i h _).1),
      prod_le_one₀ (fun i h => (hr i h _).1) (fun i h => (hr i h _).2)⟩)
  refine Eq.trans_le (integral_congr_ae (.of_forall fun x => ?_))
    (hm.weight (allowance_pos hθ).le (min_le_left _ _) hχ hχ' ht hV hP
      (card_pos.mpr hS) (card_le_univ S) hv)
  exact prod_congr rfl fun i _ => congrArg (f i) (funext (hy x i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
