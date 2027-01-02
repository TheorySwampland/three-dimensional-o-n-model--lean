module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Payment

/-! Lift the common physical cutoff to every unit direction on the moving row. The support, density law and moment order are preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer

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
    {g l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes v → H} {sensor : Modes v → Reader (A × Tag.Bits)} {src : Modes v → Reference.Source}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y₀ : (Fin z.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {n : ℕ} {Φ : Reference.Family v.K z.coordinates.detector φ sensor src
      (Trace.table z.setup.orthonormalBasis.toBasis c₀ Y₀)}
    {hT : Trace.TableData z.coordinates.drift (MvPowerSeries.subst z.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c₀ Y₀}
    (a : C.Reading J n Φ hT)
    (d : Potential.Directions (Potential.Exact.profile C) z.setup.orthonormalBasis)

open WordJet
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Actual.Ancestor.Horizon (Wide)
open Meet.Taylor (table)
open Real (exp)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

local notation "B" => z.setup.orthonormalBasis
local notation "U" => C.words J a.R
local notation "A₀" => A × Tag.Bits

open Finset
local notation "θ" => fun s j => Actual.Window.direction a.R (fun _ => -(j:ℤ)) s

theorem applied {j : ℕ → ℕ} (hw : Wide g l w J (Lag.cellScale j) C.R C.S)
    (hj : ∀ᶠ s in l, j s ≤ actual w J s)
    (h : AtBase d l J j) : Applied a d l j := by
  intro k b
  obtain ⟨r,hr,hb⟩ := h k b
  refine ⟨r,hr,fun M => ?_⟩
  obtain ⟨L,hL⟩ := hb (M+2)
  have he : ∀ᶠ s in g, ∀ j : ℕ, j ≤ actual w J s → 1 ≤ actual w J s →
      Lag.Panel.Same ((θ) s j) U (atLayer C J s j) s j :=
    Lag.Panel.edge_words a.exact a.response
  refine ⟨L,?_⟩
  filter_upwards [hL,he.filter_mono hw.sub,hj,rates a hw hj k,
    (Lag.cell_top hw).eventually_ge_atTop (k+1)] with s h₀ h₁ h₂ h₃ h₄
  obtain ⟨N,hN,hN',hf⟩ := h₀
  refine ⟨N,hN,hN',?_⟩
  intro S hs x y hx hy f₀ D hD hF
  rw [column a d s (j s) (h₁ _ h₂ (by omega))]
  exact (pull_norm (B).toBasis _ _ (mul_nonneg (Real.exp_pos _).le hD.le) h₃
    (fun i u hu => hf hs u hu i f₀ D hD hF) hx hy).trans (payment hD (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
