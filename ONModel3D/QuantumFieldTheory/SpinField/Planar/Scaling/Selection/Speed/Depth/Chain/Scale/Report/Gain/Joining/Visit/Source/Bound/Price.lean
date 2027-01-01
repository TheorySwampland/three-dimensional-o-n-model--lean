module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Scale

/-! The same parameter neighborhood controls all orders, including all rescaled placements. -/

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

variable {ξ : Fin r → ℝ}

structure PricedAt (d : ℝ) (ξ : Fin r → ℝ) : Prop where
  ordinary : ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → Plain w →
    Mark.datum o η y.x w ξ = y.standard w ξ
  positive : 0 ≤ y.exponent ξ
  upper : y.exponent ξ ≤ d
  nearby : ‖F.put o η.width (y.x ξ)‖ ≤ ‖o‖+1

theorem priced_at (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hΔ : 0 < Δ) (hd : Δ < d) :
    ∀ᶠ ξ in 𝓝 0, (fun j => g j ξ) = 0 → y.PricedAt d ξ := by
  have h := y.analytic.continuousAt.tendsto
  rw [y.anchored] at h
  have hm := ((Slot.put_limit o η).comp h).norm
  have he := y.analytic_height.continuousAt.tendsto
  rw [y.at_zero] at he
  filter_upwards [y.ordinary hi hg,he.eventually_const_le hΔ,he.eventually_le_const hd,
    hm.eventually_le_const (lt_add_one ‖o‖)] with z hr hp hu hm hz
  exact ⟨hr hz,hp,hu,hm⟩

theorem reweighted (h : y.PricedAt d ξ)
    (hb : b.val = F.period^p) {x : Config 2 n}
    (hx : Good q (b.val⁻¹ • x)) (hi : Function.Injective x) :
    Mark.datum o η y.x (shrinkBy b (L.family c (b.val⁻¹ • x))) ξ /
      (∏ i, (b.val * (L.unitAt (b.val⁻¹ • x) i).val)^y.exponent ξ) =
        y.kernel ξ n c x := by
  have hj : Function.Injective (b.val • (b.val⁻¹ • x)) := by
    rwa [smul_inv_smul₀ b.property.ne']
  have hp : 0 < ∏ i, (b.val * (L.unitAt (b.val⁻¹ • x) i).val)^y.exponent ξ :=
    prod_pos fun i _ => Real.rpow_pos_of_pos (mul_pos b.property (L.unitAt _ i).property) _
  rw [y.dilated_reading L c h.ordinary hb hx hj,smul_inv_smul₀ b.property.ne',
    mul_div_cancel_left₀ _ hp.ne']

theorem reweighted_bound (h : y.PricedAt d ξ)
    (hb : b.val = F.period^p) (hb' : 1 ≤ b.val) {x : Config 2 n}
    (hx : Good q (b.val⁻¹ • x)) (hi : Function.Injective x) :
    |y.kernel ξ n c x| ≤ max 1 (‖o‖+1) * L.majorant η c d (b.val⁻¹ • x) := by
  have hj : Function.Injective (b.val • (b.val⁻¹ • x)) := by
    rwa [smul_inv_smul₀ b.property.ne']
  have ht := y.dilated_bound L c hb hb' hx hj h.positive h.upper h.ordinary
  rw [smul_inv_smul₀ b.property.ne'] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl h.nearby)
    (L.majorant_nonneg η c _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
