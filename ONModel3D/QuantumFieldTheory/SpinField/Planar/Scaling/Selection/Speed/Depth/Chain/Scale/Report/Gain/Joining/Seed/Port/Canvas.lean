module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Letters
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A one-tile buffer suffices for every release inside the chart.
The same projection supports both the full and short observations. -/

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
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open Stress.Fixed.Construction.Mesh.Root
variable {n t : ℕ} {i : Site} {T : Finset Site}

def canvas (L N : ℕ) := region 0 L (box (N+1))

theorem covers (h : T ⊆ box R) : Covers L (canvas L R) T := by
  refine Block.region_mono ?_
  intro x hx
  obtain ⟨_,y,hy,hd⟩ := Block.mem_collar.mp hx
  rw [Critical.mem_box_norm,Nat.cast_add,Nat.cast_one,add_comm]
  exact (norm_le_norm_sub_add x y).trans (add_le_add hd (Critical.mem_box_norm.mp (h hy)))

theorem includes (hi : i ∈ box R) : tile 0 L i ⊆ canvas L R :=
  Block.tile_subset (Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hi).trans
    (Nat.cast_le.mpr (Nat.le_succ _))))

def broad (D : Layout m) (v : Site) (R L : ℕ) (T : Finset Site) : Evidence (D.State A U) :=
  stand (canvas L (combine R m)) (translation m L v) (letters D v R)
    (evidence A (combine R m) L (canvas L (combine R m)) T)

def brief (D : Layout m) (v : Site) (R L t : ℕ) (i : Site) (T : Finset Site) :
    Evidence (D.State A U) :=
  stand (canvas L (combine R m)) (translation m L v) (letters D v R)
    (short A (combine R m) L t i T)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
