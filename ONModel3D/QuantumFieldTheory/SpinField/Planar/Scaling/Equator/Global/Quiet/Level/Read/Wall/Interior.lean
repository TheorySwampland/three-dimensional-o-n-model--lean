module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Kernel
import Mathlib.Tactic.Ring

/-! Once the outer neighbours of a region are read, the conditional
log density inside the region depends only on the interior bonds.
Both the centre and the size of the surrounding box can be changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open MeasureTheory Finset StatisticalMechanics
open Prior.Volume Prior.Sheet
open Real (log)

variable {c : Site} {S T U V J N : Finset Site} {m n : ℕ} {f : Config → ℝ}

theorem Predicts.shifted (h : Predicts J U f) (c : Site) :
    Predicts (move c J) (move c U) (fun x => f (shift c x)) := by
  refine ⟨h.continuous.comp (continuous_shift c),?_,fun x => ?_⟩
  · rw [← move_union]
    exact fun _ _ he => h.support fun i hi => he _ ((mem_move c i).mpr hi)
  rw [mean_shift c J (f := fun y => Real.exp (f y)) (Real.continuous_exp.comp h.continuous),h.one]

theorem predicts_local (n : ℕ) (J U : Finset Site) (c : Site) :
    Predicts J U (fun x => kernel n (move (-c) J) (move (-c) U) (shift c x)) := by
  have h := (predicts n (move (-c) J) (move (-c) U)).shifted c
  rwa [move_back,move_back] at h

private theorem inner_only (hv : neighborhood V ⊆ V ∪ S) (hu : U ⊆ V) (m : ℕ) (x : Config) :
    kernel m S U x = log (mean (S ∪ U) (Prior.Sheet.inner m V) x) -
      log (mean S (Prior.Sheet.inner m V) x) := by
  have hn : neighborhood V ⊆ V ∪ (S ∪ U) :=
    hv.trans (union_subset_union (Subset.refl _) subset_union_left)
  have he : mean (S ∪ U) (outer m V) x = mean S (outer m V) x :=
    mean_congr outer_depends (fun i hi => by
      have : i ∉ U := fun h => hi (hu h)
      simp [this]) x
  have ha (A : Finset Site) := (mean_pos (continuous_inner' (n := m) (V := V)) inner_pos A x).ne'
  have hb := (mean_pos (continuous_outer (n := m) (V := V)) outer_pos S x).ne'
  rw [kernel,mark,mark,dens_split hn,dens_split hv,he,Real.log_mul (ha _) hb,
    Real.log_mul (ha _) hb]
  ring

theorem kernel_restrict (hv : neighborhood V ⊆ N) (hb : N \ V ⊆ S)
    (hu : U ⊆ V) (m : ℕ) (x : Config) :
    kernel m S U x = kernel m (S ∩ N) U x := by
  have he : neighborhood V ⊆ V ∪ (S ∩ N) := by
    intro i hi
    by_cases h : i ∈ V
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_inter.mpr ⟨hb (mem_sdiff.mpr ⟨hv hi,h⟩),hv hi⟩)
  have he' := he.trans (union_subset_union (Subset.refl _) inter_subset_left)
  rw [inner_only he' hu,inner_only he hu]
  have h₁ : mean (S ∪ U) (Prior.Sheet.inner m V) x =
      mean (S ∩ N ∪ U) (Prior.Sheet.inner m V) x :=
    mean_congr inner_depends (fun i hi => by simp [hv hi]) x
  have h₂ : mean S (Prior.Sheet.inner m V) x = mean (S ∩ N) (Prior.Sheet.inner m V) x :=
    mean_congr inner_depends (fun i hi => by simp [hv hi]) x
  rw [h₁,h₂]

theorem kernel_move (hv : neighborhood V ⊆ V ∪ S) (hu : U ⊆ V)
    (hm : neighborhood V ⊆ box m) (hn : neighborhood (move c V) ⊆ box n) (x : Config) :
    kernel n (move c S) (move c U) x = kernel m S U (shift c x) := by
  have he : neighborhood (move c V) ⊆ move c V ∪ move c S := by
    rw [← move_union]
    exact (move_neighbors ..).trans (map_subset_map.mpr hv)
  have hi : Prior.Sheet.inner n (move c V) = fun y => Prior.Sheet.inner m V (shift c y) :=
    funext (interior_shift hm hn)
  have hu' : move c U ⊆ move c V := map_subset_map.mpr hu
  rw [inner_only he hu',inner_only hv hu,hi,← move_union,
    mean_shift _ _ continuous_inner',mean_shift _ _ continuous_inner']

theorem kernel_local (hv : neighborhood V ⊆ N) (hb : N \ V ⊆ S)
    (hu : U ⊆ V) (hm : N ⊆ box m) (hn : move (-c) N ⊆ box n) (x : Config) :
    kernel m S U x =
      kernel n (move (-c) (S ∩ N)) (move (-c) U) (shift c x) := by
  have he : neighborhood V ⊆ V ∪ (S ∩ N) := by
    intro i hi
    by_cases h : i ∈ V
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_inter.mpr ⟨hb (mem_sdiff.mpr ⟨hv hi,h⟩),hv hi⟩)
  have ht : neighborhood (move (-c) V) ⊆ box n :=
    (move_neighbors ..).trans ((map_subset_map.mpr hv).trans hn)
  rw [kernel_restrict hv hb hu,kernel_move he hu (hv.trans hm) ht,shift_back]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
