module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join
import Mathlib.Tactic.Positivity

/-! The two real measurements use opposite sides of the same panel.
The true support of every inner menu item is contained in the original
wall box, independently of how its scalar value is computed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network TreeJet WordJet
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open scoped Classical

variable {A κ : Type} [Fintype A] {m N j B n i L : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}
    (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (f : Readout A Direction m N j ρ) (g : Readout A ℝ m N j ρ) (P : Sensor A 0 L)

local notation "U" => TreeJet.Layout.outer m (j^N) (height R (level F.ratio r i)) p

theorem front_uses (z : κ) (w : (h.inside hi f g z).ι) :
    ((h.inside hi f g z).p w).Uses ↑U :=
  (h.frontBundle hi z w).uses.mono (Finset.coe_subset.mpr Layout.nested)

theorem rear_uses (z : κ) (w : (h.outside hi f g z).ι) :
    ((h.outside hi f g z).p w).Uses (U : Set Site)ᶜ :=
  (h.rearBundle hi z w).uses

theorem front_housed (z : κ) (w : (h.inside hi f g z).ι) :
    ((h.inside hi f g z).p w).Housed P (center 0 L p) (wall L B R r i) := by
  intro a σ τ he
  apply (h.front_uses hi f g z w).inside P a
  intro x hx
  apply he
  rw [Finset.mem_coe,mem_box_norm,← sub_eq_neg_add]
  exact (le_add_of_nonneg_right zero_le_one).trans ((h.plan.zone i hi).placed.room.raw
    ⟨by rw [dist_self]; positivity,h.plan.fit L i⟩ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
