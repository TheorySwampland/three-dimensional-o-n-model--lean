module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The free box of a wide cell, seen by its narrow cells. All narrow
cells of the neighborhood have their own free boxes inside, so that the
reserve for narrow cells applies to the wide comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open LayerBridge.Surface (InRegion)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Equator.Window.Prediction (surround)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Block (tile region ball center width index pinsets)
open Carrier (resample resample_fixed resample_tower resample_test)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (combine width_combine child child_mem index_iff)
open Recovery.Letter (Sensor Word)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {c v : Site} {l g : ℕ}

theorem move_zero (V : Finset Site) : move 0 V = V := by
  ext x
  simpa only [zero_add] using mem_move (Λ := V) 0 x

/-- The volume of the wide free box. -/
@[expose] def wideBox (c : Site) (l g : ℕ) (v : Site) : Finset Site :=
  move (center c (combine g l) v) (box (4 * (5 * width (combine g l))))

private theorem size_le {k : ℕ} (hk : k ≤ combine 3 g - 4) :
    k * width l + 20 * width l ≤ 4 * (5 * width (combine g l)) := by
  rw [width_combine]
  have h : k + 20 ≤ 20 * width g := by
    unfold combine at hk
    unfold width at hk ⊢
    omega
  have := Nat.mul_le_mul_right (width l) h
  calc
    _ = (k+20) * width l := by ring
    _ ≤ 20 * width g * width l := this
    _ = _ := by ring

theorem wide_region : InRegion betaChi (region (center c l (width g • v)) l
    (move 0 (domain (combine 3 g)))) (freeVolume (wideBox c l g v)) := by
  refine (FreeExterior.finite (Finset.Subset.refl (wideBox c l g v)) (exterior 0)).region ?_
  rw [move_zero,center_wide]
  change neighborhood (region _ l (box (combine 3 g - 4))) ⊆ _
  rw [Block.region_box]
  refine (surround _ _).trans (Finset.map_subset_map.mpr (Critical.Cut.box_subset ?_))
  have := size_le (l := l) (g := g) le_rfl
  have hw : l+1 ≤ 20 * width l := by unfold width; omega
  omega

theorem wide_boxes {i : Site} (hi : i ∈ move 0 (domain (combine 3 g))) :
    move (center (center c l (width g • v)) l i) (box (4 * (5 * width l))) ⊆ wideBox c l g v := by
  rw [move_zero] at hi
  rw [center_wide]
  intro x hx
  have h₁ := (Block.mem_move_box _ _ _).mp hx
  have h₂ := (Critical.mem_box_norm (x := i) (r := combine 3 g - 4)).mp hi
  have h₃ : x - center c (combine g l) v =
      (x - center (center c (combine g l) v) l i) + width l • i := by
    simp only [center]
    abel
  refine (Block.mem_move_box _ _ _).mpr ?_
  rw [h₃]
  refine (norm_add_le _ _).trans ?_
  have h₄ : ‖width l • i‖ = (width l:ℝ) * ‖i‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℤ,norm_smul]
    simp
  rw [h₄]
  have h₅ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (width l))
  have h₆ : (((combine 3 g - 4) * width l + 20 * width l : ℕ):ℝ) ≤
      ((4 * (5 * width (combine g l)) : ℕ):ℝ) := Nat.cast_le.mpr (size_le le_rfl)
  push_cast at h₁ h₆ ⊢
  linarith only [h₁,h₅,h₆]

theorem center_opened {J : Finset Site} (hJ : J ∈ pinsets v) :
    move 0 (box g) ⊆ opened v g J := by
  rw [move_zero]
  intro j hj
  have h₀ : index 0 g j = 0 := by
    have h := child_mem g 0 ⟨j,hj⟩
    rw [child,smul_zero,zero_add] at h
    exact Block.mem_tile.mp h
  refine Finset.mem_filter.mpr ⟨Critical.Cut.box_subset (by unfold combine; omega) hj,?_⟩
  rw [h₀,add_zero]
  exact (Block.mem_pinsets.mp hJ).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
