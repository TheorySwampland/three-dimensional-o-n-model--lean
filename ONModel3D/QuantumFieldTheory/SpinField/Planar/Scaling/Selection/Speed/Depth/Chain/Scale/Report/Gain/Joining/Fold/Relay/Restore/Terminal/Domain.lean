module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Valued
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Displaced forecasts of the parent and fine letters both fit inside the core left untouched by the reporting ring. -/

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

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Block (region)
open Recovery.Layer.Band.Tree (combine iterate)
open TreeJet (Model Kernel Measured)
open TreeJet.Replace (relocate)
open TreeJet.Thick (forecast)
open TreeJet.Elevation (height)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Sensor A 0 L} {S : Finset Site} {Q : Model (↥S → A)}
    {W : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {F G X : Observable} {z : Site} {U : Finset Site} {H : ℝ}

def Enclosed (L n : ℕ) (z : Site) (U : Finset Site) :=
  StatisticalMechanics.move z (box n) ⊆ region 0 L U

theorem enclosed (h : TreeJet.Layout.Room m j d) (hd : 320 * width m ≤ d)
    (hz : dist (center 0 L p) z ≤ 10*(width m:ℝ)*width L) :
    Enclosed L (height L d) z (TreeJet.Layout.inner m j d p) := by
  intro x hx
  apply Block.mem_region.mpr
  apply h.within
  have hw : (0:ℝ) < width L := Nat.cast_pos.mpr (width_pos L)
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [← Block.center_dist 0 L]
  have ht := Block.tile_dist (Block.index_mem 0 L x)
  have hx' := (Block.mem_move_box ..).mp hx
  rw [height,Nat.cast_mul,← dist_eq_norm] at hx'
  have h₁ : 320*(width m:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (16:ℝ)*(↑(d/16:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.mul_div_le d 16
  have h₃ : (L:ℝ) ≤ width L := Nat.cast_le.mpr (by unfold width; omega)
  have h₄ : (1:ℝ) ≤ width m := Nat.one_le_cast.mpr (width_pos m)
  have hv := dist_triangle (center 0 L (Block.index 0 L x)) x (center 0 L p)
  rw [dist_comm _ x] at hv
  have hr := dist_triangle x z (center 0 L p)
  rw [dist_comm z] at hr
  linarith only [hx',h₃,ht,hv,hr,hz,mul_le_mul_of_nonneg_right h₁ hw.le,
    mul_le_mul_of_nonneg_right h₂ hw.le,mul_le_mul_of_nonneg_right h₄ hw.le]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Enclosed.outside (h : Enclosed L n z U) (P : Sensor A 0 L)
    (hw : W.Uses (U : Set Site)ᶜ) (o : J) :
    DependsOn (W.obs P o) (StatisticalMechanics.move z (box n) : Set Site)ᶜ := by
  apply hw.obs P _ o
  intro i hi v hv he
  have hv' := Block.mem_region.mp (h he)
  rw [Block.mem_tile.mp hv] at hv'
  exact hi hv'

theorem Enclosed.inside (h : Enclosed L n z (TreeJet.Layout.inner m j d p))
    (hy : DependsOn F (box n : Set Site)) (y : Site) :
    DependsOn (relocate (z-y) F)
      (region (TreeJet.Layout.bias m j d L p y) (combine (TreeJet.Layout.cell m j d) L)
        (box (TreeJet.Layout.reach m j d/2)) : Set Site) := by
  intro σ τ he
  apply hy
  intro i hi
  have hx : z+i ∈ StatisticalMechanics.move z (box n) := (mem_move z i).mpr hi
  have ht := TreeJet.Layout.lifted (m := m) (j := j) (d := d) (L := L) (p := p) (y := y)
    (n := TreeJet.Layout.reach m j d/2) |>.mpr (h hx)
  rw [add_sub_right_comm] at ht
  exact he _ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
