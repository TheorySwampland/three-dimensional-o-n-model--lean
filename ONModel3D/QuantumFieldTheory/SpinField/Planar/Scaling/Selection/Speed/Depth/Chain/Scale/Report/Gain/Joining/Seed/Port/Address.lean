module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Visible
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Adjoint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! Disclosure of the short input determines every private leaf
inside the window. No true angle is pre-read in this experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Shield.Lattice
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root
open Block (width tile region index)
open Recovery.Layer.Band.Tree (child combine le_combine)
variable {m L t R s : ℕ} {D : Layout m} {v j x : Site}

variable {A U : Type} [Nonempty A]
  {X Y : Type} {f : D.State A U → X} {b : X → Y} {σ : Shield.Layer.Sensor D}
  {a a' : D.State A U}

theorem recorded (g : Scene D L 0 t s (Shield.Lattice.axis 1 (width m • v)) σ)
    (hb : ∀ x y, (b ∘ f) x = (b ∘ f) y → Seed.read D.input v t x = Seed.read D.input v t y) :
    Single.Visible g (.record (id ∘ f)) (.record (b ∘ f)) := by
  refine ⟨⟨Subset.rfl,fun _ _ h => congrArg b h⟩,?_,?_⟩
  · intro p h x y he
    have hw := within (i := 0) (v := v) (by simpa only [origin,add_zero] using h)
    have hd := mem_move_box.mp hw
    rw [dist_zero_right] at hd
    have hs : slot D v p ∈ box (combine t m) :=
      Critical.mem_box_norm.mpr (hd.trans (Nat.cast_le.mpr (le_combine ..)))
    rw [← label hs x,← label hs y,letters,letters,hb y x he]
  rintro p _ ⟨j,_,hj⟩
  exact (notMem_empty _ hj).elim

theorem entry (he : Seed.read D.input v t a = Seed.read D.input v t a')
    (h : dist j (width m • v) ≤ t) :
    Reading.unpack (D.input a) j = Reading.unpack (D.input a') j := by
  rw [dist_eq_norm] at h
  have hs : j - width m • v ∈ box (combine t m) :=
    Critical.mem_box_norm.mpr (h.trans (Nat.cast_le.mpr (le_combine ..)))
  have hx := Reading.read_flat (A := A) D.input v a hs
  have hy := Reading.read_flat (A := A) D.input v a' hs
  rw [add_sub_cancel,he] at hx
  rw [add_sub_cancel] at hy
  exact hx.symm.trans hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
