module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! A period dilation of the local diagram reads the original kernel with one separate unit at each point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open QFTInfra.Foundation (Point Config)
open MeasureTheory Finset
open Slot (shrinkBy)
open Letter.Period.Magnetic.Initial (Layout Good Admissible good)
open Letter.Period.Magnetic.Packing (Points)

variable {n : ℕ} {q R d : ℝ} {b : Spacing} {p : ℤ}
    (L : Initial.Layout F R q) (c : Fin n → Fin 2)

variable {ξ : Fin r → ℝ} {x : Config 2 n}

theorem dilated_reading
    (hr : ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → Plain w →
      Mark.datum o η y.x w ξ = y.standard w ξ)
    (hb : b.val = F.period^p) (hx : Good q x) (hi : Function.Injective (b.val • x)) :
    Mark.datum o η y.x (shrinkBy b (L.family c x)) ξ =
      (∏ i, (b.val * (L.unitAt x i).val)^y.exponent ξ) * y.kernel ξ n c (b.val • x) := by
  have hv := L.valid c hx
  have he := hr (shrinkBy b (L.family c x))
    ((legal_scale b _).mpr hv.1) (Slot.tuned_shrink F hb hv.2.1) (fun _ => rfl)
  rw [he,standard]
  change (∏ i, ((b.val * (L.unitAt x i).val)/(1:ℝ))^y.exponent ξ) *
    Mark.moment (y.lifted ξ) (raw c (b.val • x)) = _
  simp only [div_one,kernel,ite_eq_left hi]

theorem dilated_price (hb : b.val = F.period^p) (hx : Good q x)
    (hi : Function.Injective (b.val • x))
    (hr : ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → Plain w →
      Mark.datum o η y.x w ξ = y.standard w ξ) :
    |(∏ i, (b.val * (L.unitAt x i).val)^y.exponent ξ) * y.kernel ξ n c (b.val • x)| ≤
      max 1 ‖F.put o η.width (y.x ξ)‖ * Slot.price F η.val (L.family c x) := by
  rw [← y.dilated_reading L c hr hb hx hi]
  refine (value_le F _ η _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (le_max_left ..)))
  exact (load_scale _ _ _ (L.family c x) b).trans_le
    ((L.valid c hx).load_le L.protect L.small η.nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
