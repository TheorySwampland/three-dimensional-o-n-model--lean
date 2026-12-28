module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Translate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # Cancellation of the common interior of the translated cubes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {l : ℕ} {v : Site}

/-- The part guaranteed to remain inside the cube for every unit shift. -/
def core (l : ℕ) : Finset Site :=
  if l = 0 then ∅ else box (l-1)

def edge (l : ℕ) (v : Site) : Finset Site :=
  (box l).image (v + ·) \ core l

theorem core_subset (hv : v ∈ box 1) (l : ℕ) :
    core l ⊆ (box l).image (v + ·) := by
  cases l with
  | zero => simp [core]
  | succ l =>
    simp only [core, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    intro x hx
    refine Finset.mem_image.mpr ⟨x-v,mem_box_norm.mpr ?_,add_sub_cancel _ _⟩
    push_cast
    exact (norm_sub_le _ _).trans (add_le_add (mem_box_norm.mp hx)
      (by simpa using mem_box_norm.mp hv))

theorem edge_subset (hv : v ∈ box 1) (l : ℕ) : edge l v ⊆ box (l+1) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
  rw [add_comm v u]
  apply mem_box_norm.mpr
  push_cast
  exact (norm_add_le _ _).trans (add_le_add (mem_box_norm.mp hu)
    (by simpa using mem_box_norm.mp hv))

theorem edge_card (hv : v ∈ box 1) (l : ℕ) :
    ((edge l v).card : ℝ) ≤ 6 * (2 * (l:ℝ) + 1)^2 := by
  have he : (edge l v).card + (core l).card = (box l).card := by
    rw [edge, Finset.card_sdiff_add_card_eq_card (core_subset hv l),
      Finset.card_image_of_injective _ (add_right_injective v)]
  have he' : ((edge l v).card : ℝ) + (core l).card = (box l).card := by exact_mod_cast he
  cases l with
  | zero =>
    norm_num [core,box_card] at he' ⊢
    linarith only [he']
  | succ l =>
    simp only [core, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, box_card] at he'
    push_cast at he' ⊢
    linarith only [he', Nat.cast_nonneg (α := ℝ) l]

def border (l : ℕ) (v : Site) (X : Observable) : Observable :=
  ∑ u ∈ edge l v, move u X

theorem move_average (hv : v ∈ box 1) (l : ℕ) (X : Observable) :
    move v (Displacement.average (box l) id X) =
      ((box l).card : ℝ)⁻¹ • (border l v X + ∑ u ∈ core l, move u X) := by
  rw [border, edge, Finset.sum_sdiff (core_subset hv l),
    Finset.sum_image (add_right_injective v).injOn]
  funext σ
  simp only [Pi.smul_apply, Finset.sum_apply, move, Function.comp_apply, average_apply, id_eq]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => congrArg X
    (funext fun x => congrArg σ (add_assoc v u x).symm))

theorem central_average (l : ℕ) (X : Observable) (i : Fin 3) :
    Displacement.central i (Displacement.average (box l) id X) =
      ((2 : ℝ)⁻¹ * ((box l).card : ℝ)⁻¹) •
        (border l (Displacement.step i) X - border l (-Displacement.step i) X) := by
  rw [Displacement.central, move_average (step_mem i), move_average (negative_mem i), ← smul_sub,
    add_sub_add_right_eq_sub, smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
