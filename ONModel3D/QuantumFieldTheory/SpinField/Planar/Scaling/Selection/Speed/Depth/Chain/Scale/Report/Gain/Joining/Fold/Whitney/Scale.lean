module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The shifted detector gap is small uniformly even at moving times. At order one the physical comparison scale contains the speed and is bounded by a constant multiple of it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    (C : Calibration hν ε δ M st l w Z hκ r f)

open Meet.Trajectory (Position)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers valid_along)
open Actual.Residual (view unitScale)
open Actual.Stream (difference)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Actual.Update (Layers)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "P" => (fun s => layers Z (s+1))
local notation "Q₀" => layers Z
local notation "α" => Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1
local notation "y₀" => unitScale (Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1)

variable (μ : Schedule) (i : Position l (Actual.size st.coordinates.detector
  (fun s => layers Z (s+1)) (layers Z) w 1))

local notation "j₀" => now i.val
local notation "j₁" => thenAt i.val
local notation "S₀" => smaller C.S (now i.val) (thenAt i.val)
local notation "P₁" => view i.val (fun s => layers Z (s+1))
local notation "Q₁" => view i.val (layers Z)
local notation "Sₙ" => (fun s => le_min (C.geometry.floor (now i.val s))
  (C.geometry.floor (thenAt i.val s)))

open Chain.Scale.Report (gap)
open Actual.Residual (unit_power unit_positive absorb_nat)
open Selection.Layer (displacement)

theorem gap_zero {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (Z : ℕ → Letters A) (s : ℕ) :
    gap D (fun t => layers Z (t+1)) (layers Z) s 0 = displacement D (layers Z) s := by
  rw [gap,displacement]
  have he : layers Z (s+1) 0 = layers Z s 1 := by
    apply congrArg Z
    unfold move
    omega
  rw [he]

theorem scale_le (hd : displacement D₀ (layers Z) =O[l] w) : α =O[l] w := by
  refine (hd.norm_left.add (isBigO_refl w l)).congr_left fun s => ?_
  rw [Actual.size,Meet.scale,pow_one,gap_zero]

include C in
theorem allowance {x : ℕ → Modes V} (hx : ∀ᶠ s in l, ‖x s‖ ≤ radius w s) :
    (∀ᶠ s in l, ‖x s‖ ≤ y₀ s^8) ∧
    (∀ᶠ s in l, ‖addGap D₀ Z i.val x s‖ ≤ y₀ s^8) := by
  have h := linked C
  obtain ⟨L,hL,hl⟩ := i.size
  have hh := Actual.Residual.detector h (by positivity : 0 < L+1)
    (by norm_num : ((16:ℕ):ℝ)/64 < 1)
  refine eventually_and.mp ?_
  filter_upwards [hx,h.positive.pos,C.axis.speed.pos,h.positive.large,hh,hl,
    absorb_nat (unit_positive h.positive) (by decide : 8 < 16) 2]
    with s hx hp hw hu hh hl hc
  have h₁ : ‖x s‖ ≤ y₀ s^16 := by
    rw [radius,unit_power hw] at hx
    rw [unit_power hp]
    have he : w s ≤ α s := by
      rw [Actual.size,Meet.scale,pow_one]
      exact le_add_of_nonneg_left (norm_nonneg _)
    exact hx.trans (Real.rpow_le_rpow hw.le he (by positivity))
  have h₂ : ‖gap D₀ P Q₀ s (i.val s)‖ ≤ y₀ s^16 := by
    rw [unit_power hp]
    exact hh _ (hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans hu)))
  rw [two_mul] at hc
  exact ⟨h₁.trans ((le_add_of_nonneg_right (by positivity)).trans hc),
    (norm_add_le ..).trans ((add_le_add h₂ h₁).trans hc)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
