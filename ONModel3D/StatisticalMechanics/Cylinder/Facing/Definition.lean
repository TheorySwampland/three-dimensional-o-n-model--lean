module

public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Normal
public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Split
public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Combined

/-! Realize the opposite-layer reference law with the first direction fixed at the north pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Facing

open MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {β : ℝ} {m : ℕ}

/-- A layer sampled in the stationary law and an independent stabilizer rotation. -/
abbrev Draw (N L : ℕ+) := Layer N L × H N

def rotation (p : Draw N L) : GroupO N :=
  p.2.val * (pick (normal p.1))⁻¹

def face (p : Draw N L) : Layer N L := turn L (rotation p) p.1

theorem measurable_rotation (N L : ℕ+) : Measurable (rotation (N := N) (L := L)) :=
  (measurable_subtypeVal.comp measurable_snd).mul
    ((measurable_pick N).comp (measurable_normal.comp measurable_fst)).inv

theorem measurable_turn (N L : ℕ+) :
    Measurable fun p : GroupO N × Layer N L => turn L p.1 p.2 :=
  (Spectral.continuous_turn N L).measurable

theorem measurable_turn_pair (N L : ℕ+) {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω → GroupO N) (s : Ω → Layer N L) (hg : Measurable g) (hs : Measurable s) :
    Measurable fun p => turn L (g p) (s p) := by
  have he := (measurable_turn N L).comp (hg.prodMk hs)
  rw [Function.comp_def] at he
  exact he

theorem measurable_face (N L : ℕ+) : Measurable (face (N := N) (L := L)) :=
  measurable_turn_pair N L _ _ (measurable_rotation N L) measurable_fst

theorem rotation_spec (p : Draw N L) : act (rotation p) (normal p.1) = north N := by
  have he (x : Spin N) : act (pick x)⁻¹ x = north N := by
    calc
      _ = act (pick x)⁻¹ (act (pick x) (north N)) := by rw [act_north, pick_spec]
      _ = north N := by rw [← act_mul, inv_mul_cancel, act_one]
  rw [rotation, act_mul, he, act_stabilizer]

theorem face_normal (p : Draw N L) : normal (face p) = north N := by
  by_cases hz : layerMean p.1 = 0
  · rw [normal, face, mean_turn, hz, map_zero, unit, dite_eq_left rfl]
  rw [face, normal_turn _ hz, rotation_spec]

def draw (N L : ℕ+) (β : ℝ) : Measure (Draw N L) :=
  (Stationary.law N L β).prod (haar (H N))

instance draw_probability (N L : ℕ+) (β : ℝ) : IsProbabilityMeasure (draw N L β) := by
  unfold draw
  infer_instance

def law (N L : ℕ+) (β : ℝ) : Measure (Layer N L) :=
  (draw N L β).map face

theorem face_preserving (N L : ℕ+) (β : ℝ) :
    MeasurePreserving face (draw N L β) (law N L β) :=
  ⟨measurable_face N L,rfl⟩

instance law_probability (N L : ℕ+) (β : ℝ) : IsProbabilityMeasure (law N L β) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_face N L).aemeasurable).mpr inferInstance

abbrev reference (N L : ℕ+) (β : ℝ) :=
  (law N L β).prod (Stationary.law N L β)

abbrev independent (N L : ℕ+) (β : ℝ) :=
  (Stationary.law N L β).prod (Stationary.law N L β)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Facing
end
