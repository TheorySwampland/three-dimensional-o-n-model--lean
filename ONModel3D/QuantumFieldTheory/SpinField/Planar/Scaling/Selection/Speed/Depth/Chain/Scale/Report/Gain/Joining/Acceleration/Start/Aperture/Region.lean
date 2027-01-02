module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Sides
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Active
import Mathlib.Tactic.Abel

/-! Reduce comparison of the spherical and local regularizations on one piece to the sharp comparison on ordinary words. The inverse variation is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

open Weak (Approach)
open MeasureTheory
open Network.Flow.Room (socket)
open Network.Flow.Joint.Density.Annulus (Total)
variable {Ω : Set (Point 2)} (hΩ : MeasurableSet Ω) (hz : ‖z‖ = 1)

def planar (F : Frame κ) (j : ℕ) (y : Point 2) :=
  Clip.test (Clip.charge F N j y) L (K y) (c j)

local notation "T₀" => (fun j y => Chain.root b L (planar L K N c F j y) D y (C j y) (F := F))
local notation "T₁" => (fun j y => Chain.root b L (planar L K N (fun _ => 0) F j y)
  D y (C j y) (F := F))
local notation "T₂" => (fun j y => Chain.root b L (test L K (t₀ j) (t₀ j) 0 z y)
  D y (C j y) (F := F))

include hf he hp

theorem flat_root (hw : Proper F w) (j : ℕ) (y : Point 2) :
    T₀ j y w =
      Clip.keep J (Clip.score (Clip.charge F N j y) w) * P₀ y w +
      Clip.cost (c j) (Clip.score (Clip.charge F N j y) w) * L (b.state L D F w) :=
  Clip.active b L (K y) (planar L K N c F j y) D 0 (C j y)
    hf he hp Clip.charge_local (Clip.keep J) (Clip.cost (c j))
    (fun _ _ hv => Clip.test_word _ _ _ _ hv) hw

include hΩ hz in
theorem root_region (hw : Proper F w) (hW : WholePins F N Ω w)
    (hK : ∀ v : Family, Proper F v → Plain v →
      VanishesOn (fun j y => test L K (t₀ j) (t₀ j) 0 z y (word J v) -
        planar L K N (fun _ => 0) F j y (word J v))) :
    Approach Ω (fun j y => R₀ j y w - T₀ j y w) 0 := by
  have ha : Approach Ω (fun j y => T₂ j y w - T₁ j y w) 0 :=
    sides_vanish b L D C hf he hp hK hw Ω hΩ
  have hd := ha.add ((charge_cancel N z c hΩ hz hW).right (L (b.state L D F w)))
  rw [zero_mul,add_zero] at hd
  refine hd.congr ?_
  filter_upwards [root_eventually b L K D C N z hf he hp c hw,
    root_eventually b L K D C N z hf he hp (fun _ => 0) hw] with j hj hj'
  refine .of_forall fun y => ?_
  have hq (d : ℕ → J) :
      Chain.root b L (planar L K N d F j y) D y (C j y) (F := F) w =
        Clip.keep J (Clip.score (Clip.charge F N j y) w) * Chain.root b L (K y) D y 0 (F := F) w +
        Clip.cost (d j) (Clip.score (Clip.charge F N j y) w) * L (b.state L D F w) :=
    flat_root b L K D C N hf he hp d hw j y
  rw [hj y,hj' y,hq,hq,sub_mul]
  simp only [Clip.cost,smul_zero,neg_zero,zero_mul,add_zero]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
