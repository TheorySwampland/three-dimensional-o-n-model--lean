module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Read one calibrated child in the original spin field at the displaced physical location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Anchor

open Relay.Restore Relay.Restore.Terminal
set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open Recovery.Layer.Band.Tree (combine width_combine)
open QFTInfra.Foundation (Point radius)
open Layout (point mesh)
open Stress (position)
variable {v : Point 2}

open TreeJet.Elevation (height price)
variable {ψ : RealTest} {e : Tag.Gain} {ξ κ : ℝ}

open TreeJet (Kernel Model Measured)
open Recovery.Layer.Band.Tree (one)
open Recovery.Letter.Restart.Symmetry (Group3)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {a₀ : Tariff hν ψ e ξ κ ρ} {T : Channel (width m) (A × Tag.Bits)}
    {hc : Meet.Mixing.Interior T} {P : Sensor (A × Tag.Bits) 0 L}

    {Q : Model (↥(Layout.domain m j) → A × Tag.Bits)}
    {u₁ : Letters (A × Tag.Bits)}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {ζ : ℝ} {i : Fin 2}

local notation "t" => Layout.diameter ρ τ r
local notation "wall" => (t * width L)
local notation "label" => Layout.mark p τ r v i
local notation "ring" => TreeJet.Layout.sensor m N ρ j label
local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

def Single {I : Type} [Fintype I] [MeasurableSpace I]
    {T : Channel (width m) I} (h : Layout.Zone m N j p R ρ τ r)
    (hc : Meet.Mixing.Interior T) (hx : radius v ≤ 4)
    (P : Sensor I 0 L) (Q : Model (↥(Layout.domain m j) → I))
    (f : Fin 2 → I → ℝ) (u₁ : Letters I) (y : Site) (i : Fin 2)
    (g : TreeJet.Entry.Output I (TreeJet.Layout.sensor m N ρ j (Layout.mark p τ r v i)) → ℝ)
    (B η : ℝ) :=
  let e := h.foot hx
  let W := e.sample hc
  let V := Expense.pointKernel I ⟨point p r v,point_mem e⟩

  Comparison P Q W y (Layout.smallWall L ρ τ r)
    (Q.average W V (normalized f u₁ (Layout.height τ r) i)) g B η

theorem single (ha : a₀.Late m j τ)
    (b : Ready hν hc P N j ρ C η) (hq : Measured P ν Q)
    (h : Layout.Zone m N j p R ρ τ r) (hx : radius v ≤ 4)
    (hy : dist (center 0 L (point p r v)) y ≤ 10*(width L:ℝ))
    (hs : |q.val⁻¹ / width L - (Layout.height τ r:ℝ)| ≤ 2)
    (hl : a₀.L₀ ≤ L)
    (hP : Exchange.Reads ν ψ e ξ κ γ P u₁)
    (hζ : 0 < ζ) (i : Fin 2) :
    Single h hc hx P Q mark u₁ y i
      (reading hν P (a := Layout.mark p τ r v i) (((h.foot hx).sensor hc).within) q y)
      a₀.B (a₀.total C * r.val^(-a₀.β)) := by
  have h₁ : width L ≤ width m * width L := Nat.le_mul_of_pos_left _ (width_pos _)

  have h₃ : y-center 0 L (point p r v) ∈ box (10*width L) := by
    rw [mem_box_norm,← dist_eq_norm,dist_comm,Nat.cast_mul,Nat.cast_ofNat]
    exact hy
  exact certify (i := i) ha b hq h hx ((h.foot hx).sensor hc).within hy hs h₁ hs
    (by rw [dist_self]; positivity) h₃ hl hP.admissible (point_near (h.foot hx) _) _
    (point_value hP (height_pos h).1 hζ ⟨_,point_mem (h.foot hx)⟩ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Anchor
end
