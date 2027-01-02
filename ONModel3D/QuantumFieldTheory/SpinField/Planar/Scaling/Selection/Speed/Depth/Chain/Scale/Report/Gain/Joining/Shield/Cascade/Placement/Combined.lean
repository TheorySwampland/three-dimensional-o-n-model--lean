module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Bound

/-! Charge the common list of ancestors once for the full selected product, and the local list only for each single ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}
open Frontier.Letter.Physical
open TreeLaw (fixedRows signals first live)
open Experiment.Reading (regroup)
open Thermal.Bond.Single (field)
open Recovery.Strong.Magnetic (info_mono)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset

attribute [local instance 2000] indexDecidable stopDecidable

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {pos : I → Point 2} {R : I → Spacing}
    {h u₀ : I → ℕ} {z₀ : I → Site}
open Frontier.Letter
open Experiment.Reading (groupedReader)

variable [Nonempty B]
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {n i : ℕ}
open Equator.Rigid (normalizedLaw)
open Thermal.Bond.Single (preserves)
open Letter.Packet.Field
open Letter.Packet.Field.Plane (scales)
open Letter.Packet.Field.Annulus (move_zero move_add move_integral)
open Physical.Stationary (mean)

variable {Q : FieldLaw 2} (a₁ : Layout A s pos R h u₀ z₀)
open Filter StatisticalMechanics NonGaussian Carrier
open Stationary.Measured (Compared request slack allowance)
open Real (exp)
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} {X : Ω → L.Index → B}
    {t χ V P₁ θ ε α γ : ℝ}

open Stationary.Measured (allowance_pos)
open Depth.Radial.Magnetic.Word.Restore.Product (Position Spot Wide)

variable {d : I → ℕ} {p : I → Spot}
    {δ : Position d → Spacing} {k u₁ : Position d → ℕ} {v : Position d → Site}
    {Y : ∀ i, Ω → ↥(shell (u₁ i) (v i)) → B}

set_option maxHeartbeats 1200000 in
theorem Layout.combined [Fintype I]
    (a : Layout A s (fun z : Position d => (p z.1).x) δ k u₁ v)
    (hq : Radial.System Q Δ)
    (h₀ : Pick.Allowed (normalizedLaw Q) t (request P₁ χ) ε)
    (ht : 100 ≤ t) (hw : Wide p)
    (hR : ∀ z, (δ z).val = 10*Depth.Radial.Magnetic.Word.Restore.Product.reach p d t z)
    (hi : Stationary.Interior A n) (hd : ∀ j z, L.down j z = child m z)
    (hW : Meet.Restart.Tight W₀)
    (he : ∀ z ∈ box n, ∀ ω, (regroup P m).read ω z = W₀.sensor.read ω z)
    (hχ : 0 < χ) (hχ' : χ ≤ 1) (hθ : 0 < θ) (hP : 0 < P₁)
    (hθ' : 3*θ ≤ exp (-(t^ε))) (hV : 0 ≤ V)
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
  have hv := a.bound hq h₀ ht hw hR hi hd hW he S f hf hr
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
