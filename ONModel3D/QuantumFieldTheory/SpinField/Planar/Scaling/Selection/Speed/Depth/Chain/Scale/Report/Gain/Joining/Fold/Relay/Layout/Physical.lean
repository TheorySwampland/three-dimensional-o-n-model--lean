module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The priced template uses the exact mesh and one original small
box per leg. The same centers give housing, containment of inner legs,
and the joint product estimate's clearance on the outer side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Network.Eliminate (sampleMesh)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Spaced)
open scoped Classical

def site (L : ℕ) (p : Site) (R : Spacing) (w : ℕ) (x : Point 2) :=
  center 0 L p + Collision.cell (sampleMesh R w) x

def smallWall (L : ℕ) (ρ τ r : Spacing) := diameter ρ τ r * width L

variable {A : Type} [Fintype A] {m N j B n L i t : ℕ} {p : Site} {x : Point 2}
    {R ρ τ b r : Spacing} {K : Channel (width m) A}

theorem Zone.smallWall_pos (h : Zone m N j p R ρ τ r) (L : ℕ) :
    0 < smallWall L ρ τ r :=
  Nat.mul_pos (lt_of_lt_of_le (by decide) h.leg_room.minimum) (width_pos L)

theorem Zone.smallWall_le (h : Zone m N j p R ρ τ r) (L : ℕ) :
    (smallWall L ρ τ r:ℝ) ≤ 2*ρ.val*r.val*width L := by
  rw [smallWall,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (((diameter_le ..).trans h.thin).trans
    (by linarith only [h.ample])) (Nat.cast_nonneg _)

namespace Plan

variable (h : Plan m N j B n p R ρ τ b r) (hi : i ≤ n) (hL : (B:ℝ)^n ≤ R.val*width L)

local notation "v" => level b r i
local notation "w" => wall L B R r i

include h hi hL

theorem near (hx : radius x ≤ 4) : Near L p ρ v x (site L p R w x) := by
  rw [Near,dist_comm]
  exact (h.site_error hi hL hx).trans (mul_le_mul_of_nonneg_right
    (by linarith only [(h.zone i hi).ample]) (Nat.cast_nonneg _))

theorem leg_housed (hc : Meet.Mixing.Interior K) (P : Recovery.Letter.Sensor A 0 L)
    (hx : radius x ≤ 4) :
    (((h.zone i hi).foot hx).sample hc).Housed P (site L p R w x) (smallWall L ρ τ v) := by
  refine TreeJet.Replace.housed P hc (h.zone i hi).leg_room
    ⟨h.site_error hi hL hx,?_⟩ (((h.zone i hi).foot hx).sensor hc).within
  rw [smallWall,Nat.mul_comm (diameter ρ τ v)]
  omega

theorem contained (hx : radius x ≤ R.val/16) :
    StatisticalMechanics.move (site L p R w x-center 0 L p) (box (smallWall L ρ τ v)) ⊆
      box (w-1) :=
  (h.zone i hi).inner_box (h.near hi hL (hx.trans (by linarith only [(h.zone i hi).small])))
    hx (h.fit L i) ((h.zone i hi).smallWall_le L)

theorem clear {ε : ℝ} {X : Fin t → Point 2} {n₀ : ℕ}
    (hs : 64*ρ.val ≤ ε) (he : Spaced ε X) (ho : ∀ l, 1 < radius (X l))
    (hu : ∀ l, radius (X l) ≤ 4) (hn : 0 < n₀) (hw : n₀ ≤ w) :
    Thermal.Dose.Prediction.Clear
      (fun l : Option (Fin t) => l.elim (center 0 L p) (site L p R w ∘ X))
      (fun l => l.elim n₀ (fun _ => smallWall L ρ τ v)) Finset.univ :=
  (h.zone i hi).clear hs he ho (fun l => h.near hi hL (hu l)) hn
    ((Nat.cast_le.mpr hw).trans (wall_le h.ratio L R r i))
    (fun _ => (h.zone i hi).smallWall_pos L) (fun _ => (h.zone i hi).smallWall_le L)

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
