module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Read

/-! Recover the measured derivative discrepancy at the actual displaced layer. The supported cylinder, direction, placement and measured family are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Critical Reference NonGaussian Filter Asymptotics
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Actual Network Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Weight (actual)
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m (A × Tag.Bits)} {ν : Collision.State}
    {β : ℝ} {hβ : 0 < β}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} [l.NeBot] {w J : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {j : ℕ → ℕ}
    (d : Potential.Directions (Potential.Exact.profile C) z.setup.orthonormalBasis)

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Actual.Ancestor.Horizon (Wide)
open Meet.Taylor (table)
open Meet.Reading (project)
open Real (exp)
open PowerSeries (coeff)
open Density.Transfer (insertion atLayer extent)
open Potential.Cell (value)
open Potential.Center (corrected)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

local notation "B" => z.setup.orthonormalBasis
local notation "A₀" => A × Tag.Bits
local notation "e₀" => fun s => Depth.move (-(j s:ℤ)) s
local notation "p₀" => Potential.Exact.profile C

theorem result (hw : Wide g l w J (Lag.cellScale j) C.R C.S)
    (ht : ∀ᶠ s in l, j s ≤ actual w J s) (k b : ℕ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ L : ℕ, ∀ᶠ s in l,
      ∀ {N : ℕ} (hi : extent b (j s) ≤ N) (hN : N+j s^2 ≤ C.S ((e₀) s)),
      ∀ {E : Finset Site} (hs : E ⊆ box (extent b (j s))),
      ∀ x : Modes v, ‖x‖ ≤ 1 → ∀ i : Fin z.rank, ∀ f : (↥E → A₀) → ℝ,
        Moment (table (layers Z s (-(j s:ℤ))) (C.samples s (-(j s:ℤ))).positive E) r 1 f →
        |coeff k (error (atLayer C J s (j s)) 0 (j s) (insertion d s (j s) i) x (B i) (box N) f) -
          coeff k (Terminal.defect hβ (p₀).lower (p₀).F (d.T i) ((e₀) s) x ((p₀).R ((e₀) s))
            (hi.trans (Nat.le_add_right N (j s^2))) hN
            (fun a => PowerSeries.C (f (project hs a)))
            (Spread.packet (show N+j s^2 ≤ N+j s^2 from le_rfl)
              (value hβ (p₀).lower (corrected hβ (p₀).lower (p₀).F (d.V i))
                ((e₀) s) x ((p₀).R ((e₀) s)) (j s^2))))| ≤ exp (-(L:ℝ)*j s) := by
  obtain ⟨r,hr,h⟩ := observed d (Lag.cell_position hw).1 (Scope.position hw) k b
  refine ⟨r,hr,fun L => ?_⟩
  filter_upwards [h L,ht] with s hs hu N hi hN E hf x hx i f htest
  have hi' : Row.index w J s (-(j s:ℤ)) = (e₀) s := by
    simp only [Row.index,Int.natAbs_neg,Int.natAbs_natCast,ite_eq_left hu]
  rw [atLayer,Row.rows,hi']
  exact hs (C.samples s (-(j s:ℤ))) hi hN hf x hx i f htest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
