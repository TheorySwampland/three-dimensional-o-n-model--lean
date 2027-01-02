module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Certify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Nesting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The point input and its parent block are compared with a single template readout, without changing the fine model, the physical wall, or the reported sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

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
    {P' : Sensor (A × Tag.Bits) 0 (combine m L)}
    {Q : Model (↥(Layout.domain m j) → A × Tag.Bits)}
    {u₁ u₀ : Letters (A × Tag.Bits)}
    {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {ζ : ℝ} {i : Fin 2}

local notation "t" => Layout.diameter ρ τ r
local notation "wall" => (t * width L)
local notation "label" => Layout.mark p τ r v i
local notation "ring" => TreeJet.Layout.sensor m N ρ j label
local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

def Both {I : Type} [Fintype I] [MeasurableSpace I]
    {T : Channel (width m) I} (h : Layout.Zone m N j p R ρ τ r)
    (hc : Meet.Mixing.Interior T) (hp : ‖p‖ ≤ width m) (hx : radius v ≤ 4)
    (P : Sensor I 0 L) (Q : Model (↥(Layout.domain m j) → I))
    (f : Fin 2 → I → ℝ) (u₁ u₀ : Letters I) (y : Site) (i : Fin 2)
    (g : TreeJet.Entry.Output I (TreeJet.Layout.sensor m N ρ j (Layout.mark p τ r v i)) → ℝ)
    (B η : ℝ) :=
  let e := h.foot hx
  let W := e.sample hc
  let x := point 0 (parent m r) v
  let V := Expense.pointKernel I ⟨point p r v,point_mem e⟩
  let V' := TreeJet.Entry.sample T (0,{x}) (parent_mem e hc (reserve h) (parent_dist hp r v))
  Comparison P Q W y (Layout.smallWall L ρ τ r)
      (Q.average W V (normalized f u₁ (Layout.height τ r) i)) g B η ∧
    Comparison P Q W y (Layout.smallWall L ρ τ r)
      (Q.average W V' (onParent f u₀ (Layout.height τ (parent m r)) i x)) g B η

theorem height_pos (h : Layout.Zone m N j p R ρ τ r) :
    0 < Layout.height τ r ∧ 0 < Layout.height τ (parent m r) := by
  have hd : t ≤ Layout.height τ r :=
    Nat.cast_le.mp ((Nat.floor_le
      (mul_nonneg ρ.property.le (Nat.cast_nonneg (Layout.height τ r)))).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg _) h.unit_le))
  have hm := reserve h
  have hu := (parent_height m τ r).2
  have hw := width_pos m
  refine ⟨by omega,Nat.pos_of_ne_zero ?_⟩
  intro he
  rw [he,zero_add,mul_one] at hu
  omega

theorem dual (ha : a₀.Late m j τ)
    (b : Ready hν hc P N j ρ C η) (hq : Measured P ν Q)
    (h : Layout.Zone m N j p R ρ τ r) (hp : ‖p‖ ≤ width m) (hx : radius v ≤ 4)
    (hy : dist (center 0 L (point p r v)) y ≤ 10*(width L:ℝ))
    (hs : |q.val⁻¹ / width L - (Layout.height τ r:ℝ)| ≤ 2)
    (hl : a₀.L₀ ≤ L) (he : P' = (one P m (Meet.Terminal.rule hc)).output)
    (hP : Exchange.Reads ν ψ e ξ κ γ P u₁) (hQ : Exchange.Reads ν ψ e ξ κ γ P' u₀)
    (hζ : 0 < ζ) (i : Fin 2) :
    Both h hc hp hx P Q mark u₁ u₀ y i
      (reading hν P (a := Layout.mark p τ r v i) (((h.foot hx).sensor hc).within) q y)
      a₀.B (a₀.total C * r.val^(-a₀.β)) := by
  have h₁ : width L ≤ width m * width L := Nat.le_mul_of_pos_left _ (width_pos _)
  have h₂ : width (combine m L) ≤ width m * width L := by rw [width_combine,mul_comm]
  have h₃ : y-center 0 L (point p r v) ∈ box (10*width L) := by
    rw [mem_box_norm,← dist_eq_norm,dist_comm,Nat.cast_mul,Nat.cast_ofNat]
    exact hy
  let x := point 0 (parent m r) v
  have ht := parent_dist hp r v
  have h₄ : dist (center 0 L (point p r v)) (center 0 (combine m L) x) ≤
      10*(width m:ℝ)*width L := (centers L ht).trans (by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (width m)) (Nat.cast_nonneg (width L))])
  have h₅ : a₀.L₀ ≤ combine m L := hl.trans (Nat.le_add_left ..)
  obtain ⟨hd,hd'⟩ := height_pos h
  constructor
  · exact certify (i := i) ha b hq h hx ((h.foot hx).sensor hc).within hy hs h₁ hs
      (by rw [dist_self]; positivity) h₃ hl hP.admissible (point_near (h.foot hx) _) _
      (point_value hP hd hζ ⟨_,point_mem (h.foot hx)⟩ i)
  exact certify (i := i) ha b hq h hx ((h.foot hx).sensor hc).within hy hs h₂
    (parent_error h.base hs) h₄ (near_parent h.base hy ht) h₅ hQ.admissible
    (parent_near (h.foot hx) hc (reserve h) ht) _
    (parent_value hc he hQ hd' hζ (parent_mem (h.foot hx) hc (reserve h) ht) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
