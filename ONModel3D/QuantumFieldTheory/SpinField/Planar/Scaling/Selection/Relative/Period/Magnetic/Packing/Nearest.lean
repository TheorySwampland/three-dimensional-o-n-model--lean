module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Cube
import Mathlib.Tactic.Positivity

/-! The actual cutoff distance to the nearest other site. In a
continuous tuple it is measurable, and on the lattice it lies
between a single mesh step and the unit cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open Finset MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped ENNReal

variable {I : Type} [DecidableEq I] (δ : I → I → ℝ) (s : Finset I) (i : I)

def nearest := (insert (1:ℝ) ((s.erase i).image (δ i))).min' (insert_nonempty _ _)

theorem nearest_link : nearest δ s i = 1 ∨ ∃ j ∈ s, j ≠ i ∧ nearest δ s i = δ i j := by
  have h : nearest δ s i ∈ insert (1:ℝ) ((s.erase i).image (δ i)) := min'_mem _ _
  rcases mem_insert.mp h with h|h
  · exact Or.inl h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  exact Or.inr ⟨j,(mem_erase.mp hj).2,(mem_erase.mp hj).1,he.symm⟩

theorem nearest_nonneg (h : ∀ i j, 0 ≤ δ i j) : 0 ≤ nearest δ s i := by
  rcases nearest_link δ s i with he|⟨j,_,_,he⟩
  · rw [he]; exact zero_le_one
  · rw [he]; exact h i j

theorem nearest_le_one : nearest δ s i ≤ 1 := min'_le _ _ (mem_insert_self _ _)

theorem nearest_le {j : I} (hj : j ∈ s) (hji : j ≠ i) : nearest δ s i ≤ δ i j :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨hji,hj⟩)))

theorem lt_nearest {r : ℝ} :
    r < nearest δ s i ↔ r < 1 ∧ ∀ j ∈ s.erase i, r < δ i j := by
  constructor
  · intro h
    exact ⟨h.trans_le (nearest_le_one _ _ _),fun j hj =>
      h.trans_le (nearest_le _ _ _ (mem_erase.mp hj).2 (mem_erase.mp hj).1)⟩
  rintro ⟨hr,hj⟩
  rw [nearest,lt_min'_iff]
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact hr
  obtain ⟨j,hj',rfl⟩ := mem_image.mp ht
  exact hj j hj'

variable {m k : ℕ} {α : ℝ}

theorem gap_lower (x y : Grid m) (h : y ≠ x) : (width m:ℝ)⁻¹ ≤ gap m x y := by
  have hz : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun he => h (Subtype.ext he.symm))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have h1 : 1 ≤ ((x.val - y.val) j).natAbs := Int.natAbs_pos.mpr hj
  have hn : 1 ≤ ‖(x.val-y.val) j‖ := by
    rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast h1
  rw [gap,← one_div]
  exact div_le_div_of_nonneg_right (hn.trans (norm_le_pi_norm _ _)) (Nat.cast_nonneg _)

theorem grid_lower (s : Finset (Grid m)) (x : Grid m) :
    (width m:ℝ)⁻¹ ≤ nearest (gap m) s x := by
  rcases nearest_link (gap m) s x with he|⟨y,_,h,he⟩
  · rw [he]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ width m from width_pos _))
  · rw [he]; exact gap_lower x y h

theorem grid_nearest (hα : 0 ≤ α) (hu : 2*α < 3) (A : Finset (Grid m)) (k : ℕ) :
    (∑ s ∈ A.powersetCard k, (((width m:ℝ)^3)⁻¹)^k *
      ∏ i ∈ s, (nearest (gap m) s i)^(-α)) ≤ rate 27 α ^ k * (k.factorial:ℝ)^(α/3-1) :=
  grid_bound m hα hu (fun s i _ => ⟨(inv_nonneg.mpr (Nat.cast_nonneg _)).trans
    (grid_lower s i),(nearest_link _ s i).imp_left Eq.ge⟩) A k

abbrev Points (k : ℕ) := Fin k → Fin 3 → ℝ

def distance (x : Points k) (i : Fin k) :=
  nearest (fun j l => dist (x j) (x l)) univ i

theorem measurable_distance (i : Fin k) : Measurable (fun x => distance x i) := by
  apply measurable_of_Ioi
  intro r
  have he : (fun x => distance x i) ⁻¹' Set.Ioi r =
      {x : Points k | r < (1:ℝ)} ∩ ⋂ j ∈ univ.erase i, {x | r < dist (x i) (x j)} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioi,distance,lt_nearest,Set.mem_inter_iff,Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [he]
  exact (measurableSet_lt measurable_const measurable_const).inter <|
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply j))

theorem cube_nearest (hα : 0 ≤ α) (hu : 2*α < 3) (k : ℕ) :
    (∫⁻ x : Points k, ENNReal.ofReal (∏ i, distance x i ^ (-α)) ∂Measure.pi (fun _ => cube)) ≤
      ENNReal.ofReal (rate 8 α ^ k * (k.factorial:ℝ)^(α/3)) := by
  apply cube_bound hα hu
  intro x i
  let δ := fun j l => dist (x j) (x l)
  refine ⟨nearest_nonneg δ univ i (fun _ _ => dist_nonneg),?_⟩
  rcases nearest_link δ univ i with he|⟨j,_,h,he⟩
  · exact Or.inl he.ge
  · exact Or.inr ⟨j,h,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
