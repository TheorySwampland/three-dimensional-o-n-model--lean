module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Chart
import Mathlib.Tactic.Abel

/-! Recenter a full record at any coarse cell. The fine letter at
a child agrees with the flattened local record on the whole chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (width index center)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child combine offset index_iff child_mem)
open Reflect.Trial (rungAt rung_centered)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m L R ℓ : ℕ} {v i j : Site}

def unpack (w : Site → Word A m) (j : Site) : A := w (index 0 m j) (offset m j)

theorem unpack_child (w : Site → Word A m) (v : Site) (b : ↥(box m)) :
    unpack w (child m v b) = w v b := by
  have he := Block.mem_tile.mp (child_mem m v b)
  have hb : offset m (child m v b) = b := by
    refine Subtype.ext ?_
    change child m v b - width m • index 0 m (child m v b) = b.val
    rw [he,child,add_sub_cancel_left]
  rw [unpack,hb,he]

theorem unpack_add (w : Site → Word A m) (v j : Site) :
    unpack w (width m • v + j) = w (v + index 0 m j) (offset m j) := by
  have he : width m • v + j = child m (v + index 0 m j) (offset m j) := by
    simp only [child,smul_add,Recovery.Layer.Band.Tree.offset]
    abel
  rw [he,unpack_child]

variable [Nonempty A]

theorem read_flat {X : Type} (w : X → Site → Word A m) (v : Site) (x : X)
    (hj : j ∈ box (combine R m)) :
    Carrier.extend (Angle.flat (Seed.read w v R x)) j = unpack (w x) (width m • v + j) := by
  rw [unpack_add,Carrier.extend,dite_eq_left hj]
  rfl

def shift (m L : ℕ) (v : Site) (σ : Ω) :=
  StatisticalMechanics.shift (Block.center 0 L (width m • v)) σ

theorem shifted (m L : ℕ) (v i : Site) (b : ↥(box m)) (σ : Ω) :
    StatisticalMechanics.shift (Block.center 0 L (child m i b)) (shift m L v σ) =
    StatisticalMechanics.shift (Block.center 0 L (child m (v+i) b)) σ := by
  funext j
  simp only [StatisticalMechanics.shift,shift,Block.center,child,zero_add,smul_add,add_assoc]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {P : Sensor A 0 L} {p : Reference.Letters A} {κ δ : ℝ}

theorem translated {X : Type} (w : X → Site → Word A m) (v i : Site) (x : X)
    (σ : Ω) (a : ↥(box m)) (h : Reported ν p P κ δ)
    (hw : Trace.window (ℓ+1+7) (child m i a) ⊆ box (combine R m)) :
    rungAt ν P ℓ (child m i a) (Angle.flat (Seed.read w v R x)) (shift m L v σ) =
    carry L (child m (v+i) a) (rung P (level ν L (gen L)) ℓ) (unpack (w x)) σ := by
  rw [rungAt,carry,carry,shifted]
  refine congrFun ((rung_centered h ℓ).letters ?_) _
  intro j hj
  change Carrier.extend _ (child m i a + j) = unpack (w x) (child m (v+i) a + j)
  rw [read_flat w v x (hw ((mem_move _ _).mpr hj))]
  simp only [child,smul_add,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Reading
end
