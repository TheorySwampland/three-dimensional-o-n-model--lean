module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch

/-! The spin observation table has the same amplitudes as the full-layer vacuum
after splitting the core, ring and exterior coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block layer Bit)
open Plane.Bridge (Config)
open Recovery.Block.Variation (cell)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

def vacuumAt (ν : ProbabilityMeasure Config) (D : Finset Bit) :
    EuclideanSpace ℂ (Pattern D) :=
  Wave.full (Plane.data ν) D

theorem norm_vacuumAt (ν : ProbabilityMeasure Config) (D : Finset Bit) :
    ‖vacuumAt ν D‖ = 1 :=
  Wave.norm_full (Plane.data ν) D

theorem vacuumAt_sample (i n m : ℕ) :
    vacuumAt (Plane.sample n) (block m (layer n)) = Wave.state.val (i,n,m) :=
  rfl

variable {A P D : Finset Sweep.Site}

theorem joint_region_weight (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hp : P ⊆ D)
    (m : ℕ) (w : Pattern (block m D)) :
    let e := regionCoordinates (Plane.block_mono (le_refl m) ha) (Plane.block_mono (le_refl m) hp)
    Clamp.joint ν.toMeasure (Entry.head A P m) (Entry.observe (block m D \ block m P))
      (e w).1 (e w).2 = UniqueCFT.Entropy.weight (Plane.data ν) w := by
  let e := regionCoordinates (Plane.block_mono (le_refl m) ha) (Plane.block_mono (le_refl m) hp)
  have hread (σ : Config) : e (Entry.observe (block m D) σ) =
      (Entry.head A P m σ,Entry.observe (block m D \ block m P) σ) := rfl
  change Clamp.joint ν.toMeasure (Entry.head A P m) (Entry.observe (block m D \ block m P))
    (e w).1 (e w).2 = UniqueCFT.Entropy.weight (Plane.data ν) w
  rw [Clamp.joint,Matrix.of_apply,UniqueCFT.Entropy.weight,Plane.data,ProbabilityMeasure.toMeasure_map,
    measureReal_def,measureReal_def,Measure.map_apply Plane.measurable_word (measurableSet_cylinder w)]
  congr 2
  ext σ
  change (Entry.head A P m σ = (e w).1 ∧
    Entry.observe (block m D \ block m P) σ = (e w).2) ↔ Entry.observe (block m D) σ = w
  rw [← e.injective.eq_iff,hread]
  constructor
  · rintro ⟨hx,hy⟩
    exact Prod.ext hx hy
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem vacuumAt_region_coordinates (ν : ProbabilityMeasure Config) (ha : A ⊆ P) (hp : P ⊆ D)
    (m : ℕ) (w : Pattern (block m D)) :
    let e := regionCoordinates (Plane.block_mono (le_refl m) ha) (Plane.block_mono (le_refl m) hp)
    let p := Clamp.joint ν.toMeasure (Entry.head A P m) (Entry.observe (block m D \ block m P))
    vacuumAt ν (block m D) w = (Real.sqrt (p (e w).1 (e w).2) : ℂ) := by
  let e := regionCoordinates (Plane.block_mono (le_refl m) ha) (Plane.block_mono (le_refl m) hp)
  change (Real.sqrt (UniqueCFT.Entropy.weight (Plane.data ν) w) : ℂ) =
    (Real.sqrt (Clamp.joint ν.toMeasure (Entry.head A P m) (Entry.observe (block m D \ block m P))
      (e w).1 (e w).2) : ℂ)
  rw [joint_region_weight ν ha hp m w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
