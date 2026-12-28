module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Embed the physical cube in the annulus at an integer translate.
Every support in the cube fits the same annulus, even before passing
to fine meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open Scaling.Equator.Window Stress.Fixed.Construction.Displacement.Report
open LayerBridge.Patch (cell mem_cell)
open PhaseDiagram.Pressure (box_mem_iff)
open White (Index signal)
open White.Predict (Coord)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Panel (radius)
local notation "Ω" => SpinConfiguration 2

def origin (a : Spacing) : Site := Pi.single 0 (8 * (Recovery.Layer.radius a : ℤ))

theorem radius_pos (a : Spacing) : 0 < radius a :=
  Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (inv_pos.mpr a.property))

theorem radius_grows : Tendsto radius atBot atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) Recovery.Layer.grows

variable {a : Spacing} {Y : Ramp.Panel}

theorem in_band {x : Site} (hx : x ∈ location a ⁻¹' cube) :
    x - origin a ∈ White.band (radius a) := by
  let n := Recovery.Layer.radius a
  have h := mem_cell.mp (show x ∈ cell n (Recovery.Layer.center n)
    from Recovery.Layer.cover a hx)
  have hn : 0 < n := Nat.ceil_pos.mpr (inv_pos.mpr a.property)
  change x - Pi.single 0 (8*(n:ℤ)) ∈ box (3*(4*n)) \ box (2*(4*n)-1)
  rw [Finset.mem_sdiff,box_mem_iff,box_mem_iff]
  constructor
  · intro i
    have hi := h i
    by_cases he : i = 0
    · subst i
      simp only [Pi.sub_apply,Recovery.Layer.center,Pi.single_eq_same] at hi ⊢
      omega
    simp [Recovery.Layer.center,he] at hi ⊢
    omega
  intro ht
  have hh := ht 0
  have hi := h 0
  simp only [Pi.sub_apply,Recovery.Layer.center,Pi.single_eq_same] at hi hh
  omega

def embed (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube) :
    Coord Y ↪ Index (radius a) where
  toFun i := (⟨i.1.val - origin a,in_band (h i.1.property)⟩, i.2)
  inj' := by
    intro i j he
    have hx : i.1.val - origin a = j.1.val - origin a :=
      congrArg Subtype.val (Prod.mk.inj he).1
    exact Prod.ext (Subtype.ext (sub_left_injective hx)) (Prod.mk.inj he).2

theorem read_embed (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube)
    (ν : ProbabilityMeasure Ω) (T : ℝ) (σ : Ω) (i : Coord Y) :
    signal ν T (radius a) (moveSpin (origin a) σ) (embed h i) =
      White.amplitude ν T (radius a) * (σ i.1.val).val i.2 := by
  change White.amplitude ν T (radius a) * (σ (origin a + (i.1.val - origin a))).val i.2 = _
  rw [add_comm,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression
end
