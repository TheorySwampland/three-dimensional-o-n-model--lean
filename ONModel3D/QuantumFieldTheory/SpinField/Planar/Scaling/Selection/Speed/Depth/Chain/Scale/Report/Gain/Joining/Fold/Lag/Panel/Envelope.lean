module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Recorded

/-! The physical charge, with both the argument and the derivative of the actual coordinate already applied, has the required uniform moment bound on its own lower law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)



open TreeJet (late)
open Meet.Weight (actual)
open Meet.Trajectory (layer)
open Real (exp)

variable {J : ℕ → ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}

omit [FiniteDimensional ℝ X] in
theorem basis_envelope (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (k n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in late g (actual w J), ∀ a : I, ∀ x, ‖x‖ ≤ 1 →
      Potential.Posterior.Envelope (Z (previous z)) k (2*n) (exp (ε*z.2))
        (fun u => fieldSeries d z.1 z.2 u a x) := by
  apply eventually_all.mpr
  intro a
  obtain ⟨_,_,h⟩ := Cell.bundle p.series (d.solved a) k n hn
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  filter_upwards [late_gain hε C,
    (lower_time hw hJ).eventually hc,(lower_time hw hJ).eventually p.geometry.positions]
    with z hC hs ht x hx
  let t := previous z
  have h₀ := (hs x hx (p.R (previous z)) (by omega) (z.2^2)).1
  have he : p.q t (p.R t) = Z t := congrArg Z ht
  change Potential.Posterior.Envelope (Z t) k (2*n) _
    (Cell.value hκ p.lower (d.columnAt (B a)) t x (p.R t) (z.2^2))
  rw [d.columnAt_basis,← he]
  refine h₀.mono le_rfl le_rfl ?_
  change C * Meet.Green.discount 1 ((p.R t:ℤ) - p.R t) ≤ exp (ε*z.2)
  simpa only [sub_self,Meet.Green.discount,Int.natAbs_zero,Nat.cast_zero,mul_zero,
    Real.exp_zero,mul_one] using hC

theorem charge_envelope (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (h₀ : ∀ s, R s 0 = 0)
    (k n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in late g (actual w J), ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Potential.Posterior.Envelope (Z (previous z)) k (2*n) (exp (ε*z.2))
        (charge d R z.1 z.2 x y) := by
  filter_upwards [basis_envelope d hw hJ k n hn (half_pos hε),
    late_price B.toBasis hR k (half_pos hε)] with z hs ht x hx y hy i hi
  have he := pulled B.toBasis (Actual.Window.direction_zero h₀ (fun _ => -(z.2:ℤ)) z.1)
    (n := i) (k := 2*n) (by omega) (Real.exp_pos (ε/2*z.2)).le (Lag.field_graded d z.1 z.2)
    (p := Z (previous z)) (fun a x hx => (hs a x hx).mono hi le_rfl le_rfl) hx hy
  refine he.trans ((mul_le_mul_of_nonneg_right (ht i hi) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
