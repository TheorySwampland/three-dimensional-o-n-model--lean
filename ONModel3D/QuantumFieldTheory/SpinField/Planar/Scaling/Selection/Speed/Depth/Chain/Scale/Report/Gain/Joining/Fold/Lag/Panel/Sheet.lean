module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Common

/-! Choose the comparison depth after the requested accuracy and lag length. Pay the nested cutoff discrepancy uniformly over all the lags at that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)


open Shift.Scale (Bounded factor)
open Network
variable [FiniteDimensional ℝ X] {ρ : Type} (F : Flow.Frame ρ)
    (z : ℝ) (a : Fin 2 → A → ℝ) (ha : ∀ i x, |a i x| ≤ 1)
    {J : ℕ → ℝ}
local notation "t₀" => fun s => move (-(j s:ℤ)) s
local notation "y₀" => cellScale j

open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Meet (depth lower_depth)
open Meet.Weight (actual)

theorem at_depth (hw : PositiveScale l w) (b : ℕ) :
    ∀ᶠ D in atTop, Tendsto (depth w D) l atTop ∧
      ∀ᶠ s in l, ∀ i ≤ depth w b s, 4*i ≤ depth w D s := by
  filter_upwards [eventually_ge_atTop (4*(b+1))] with D hD
  constructor
  · have hd := hw.window_top.const_mul_atTop
      (show (0:ℝ) < D by exact_mod_cast (show 0 < D by omega))
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hd.eventually_ge_atTop (n:ℝ)] with s hs
    exact Nat.cast_le.mp (hs.trans (lower_depth w D s))
  filter_upwards [hw.upper_depth b,hw.large] with s hs ht i hi
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (lower_depth w D s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (zero_le_one.trans ht))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans hs) (Nat.cast_nonneg _)

variable (d : Directions p B)
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Actual.Test.Dual A))}

include ha in
theorem common_cutoff (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hS : J ≤ fun s => (Actual.Integrability.cap S s:ℝ))
    (hR : J ≤ fun s => (Actual.Integrability.cap (Horizon.reserve p.R) s:ℝ))
    (hl : l ≤ g) (hreal : Floors g Z (scaled z a))
    (hg : Meet.Trajectory.Growth g (fun s => layer (R s))) (n L b : ℕ) :
    ∀ᶠ D₀ in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i ≤ depth w b s,
      ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ k,
      let j := depth w D₀ s
      |volume F i j * (coeff n (localAt d (scaled z a) (marks F i j k) R s j j x y) -
        coeff n (localAt d (scaled z a) (marks F i j k) R s j (j+1) x y))| ≤ C * ‖w s ^ L‖ := by
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have ht := (Contact.room hw hJ.nonneg hJ.room).interior
  filter_upwards [at_depth hw' b,hw'.decay one_pos (lower_depth w) L] with D₀ hD hprice
  obtain ⟨A,hA,ha₀⟩ := cutoff_difference F z a ha d
    (cell_wide hw hJ hS hR hl hD.1 ((ht D₀).filter_mono hl)) hreal hg n
  obtain ⟨U,hU,hu⟩ := hprice.exists_pos
  refine ⟨A*U,mul_nonneg hA hU.le,?_⟩
  filter_upwards [hD.2,ha₀,hu.bound] with s hs he hp i hi x hx y hy k
  intro j
  rw [mul_assoc]
  exact (he i (hs i hi) k x hx y hy).trans (mul_le_mul_of_nonneg_left
    ((Real.le_norm_self _).trans hp) hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
