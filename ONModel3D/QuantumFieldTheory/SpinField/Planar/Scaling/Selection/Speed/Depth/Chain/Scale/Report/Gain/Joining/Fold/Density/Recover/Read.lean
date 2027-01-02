module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Budget

/-! Compare a real displaced observation and the terminal defect. The moment order is common to all directions, all finite supports in the prescribed box and all requested precisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual
open Critical
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Potential.Perturb (differential)
open Real (exp)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j e : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Potential.Directions p B)

open Meet.Taylor (table)
open Meet.Reading (project)
open Potential.Cell (value)
open Potential.Center (corrected)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Density.Transfer (extent)
open PowerSeries (coeff)
variable [l.NeBot] (he : Tendsto e l g)
    (hW : Scope.Window l (Scope.scale j) (p.R ∘ e) (S ∘ e))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
include he hW in
theorem observed (k b : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ M : ℕ, ∀ᶠ s in l,
      ∀ Q : Meet.Reading.Sample (Test.tests A) (Z (e s)),
      ∀ {N : ℕ} (hi : extent b (j s) ≤ N) (hN : N+j s^2 ≤ S (e s)),
      ∀ {E : Finset Site} (hs : E ⊆ box (extent b (j s))),
      ∀ x, ‖x‖ ≤ 1 → ∀ i, ∀ f : (↥E → A) → ℝ,
        Moment (table (Z (e s)) Q.positive E) r 1 f →
        |coeff k (error (Lag.Panel.localWords Q.law (measured_rows (Jet.row p.R p.F) (e s)))
          0 (j s) (fun x _ a => Lag.Panel.field d (e s) (j s) a i x) x (B i) (box N) f) -
          coeff k (Terminal.defect hκ p.lower p.F (d.T i) (e s) x (p.R (e s))
            (hi.trans (Nat.le_add_right N (j s^2))) hN
            (fun a => PowerSeries.C (f (project hs a)))
            (Spread.packet (show N+j s^2 ≤ N+j s^2 from le_rfl)
              (value hκ p.lower (corrected hκ p.lower p.F (d.V i)) (e s) x (p.R (e s)) (j s^2))))| ≤
          exp (-(M:ℝ)*j s) := by
  obtain ⟨r,a,hr,hc⟩ := order d he hW k
  refine ⟨r,hr,fun M => ?_⟩
  obtain ⟨D,hD⟩ := budget hW.live b a M
  filter_upwards [hc D,hD,he.eventually (measured p k)] with
    s hc hD hm Q N hi hN E hs x hx i f hf
  let v := fun (x _ : X) (a : Recovery.Letter.Word A (j s^2)) =>
    Lag.Panel.field d (e s) (j s) a i x
  have hF := Potential.Perturb.Pick.form (p.u k)
    ((p.series.built (e s)).backward k (p.R (e s)))
  have hu := identity hκ p.lower p.F (d.T i) (e s) x (p.R (e s)) Q hm.2.1 hm.1
    (hm.2.2 x hx) hF hs (hi.trans (Nat.le_add_right N (j s^2))) le_rfl hN f v (B i)
  have hv : v x (B i) = value hκ p.lower (corrected hκ p.lower p.F (d.V i))
      (e s) x (p.R (e s)) (j s^2) := basis d (e s) (j s) i x
  rw [hv] at hu
  rw [hu]
  exact (test_bound Q.positive hm.1 (by omega : 0 < r) (hc x hx i)
    (Real.exp_pos _).le hs _ hf).trans hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
