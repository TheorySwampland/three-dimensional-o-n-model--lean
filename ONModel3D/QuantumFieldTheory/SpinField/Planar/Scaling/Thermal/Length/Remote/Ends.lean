module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Record

/-! Evaluate the common finite-volume test on both of the weak
ends. The two graphs share the outer separation and the inner
test radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open NonGaussian.Bridge (freeGraph response)
open Arrival (place place_eq)
open Weak (Trial trial_of_field right left offset mergedGraph mergedPos sample)
open Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (mean)

variable {s t N l : ℕ} {β K : ℝ} {hb : 0 ≤ β}

theorem Uniform.ordinary_trial (h : Uniform hb K N l t)
    (hs : 1 ≤ s) (hu : 4*(l*t) ≤ s) (hN : 44*s ≤ N)
    (x : ↥(box N)) (hx : x.val ∈ box (10*s)) :
    Trial (freeGraph hb (box N)) (offset s N) (place N (Wire.center s)) x
      (right s N) β K s t := by
  apply trial_of_field
  intro z hz
  have hu' : l*t ≤ s := by omega
  have hc : Linear.Clear (1 : ↥(box N) → ℝ) (Wire.center s+z) (l*t) :=
    ⟨zero_le_one,le_rfl,fun _ hv => Cut.box_subset hN (shifted_room hu' hz hv),fun _ _ => rfl⟩
  have ha (y : ↥(box N)) (hy : y ∈ right s N) :
      y.val-(Wire.center s+z) ∉ box (l*t) := by
    rw [← sub_sub]
    exact zone_small hs hu hz (Weak.mem_right.mp hy)
  have ht := h.ordinary (right s N) _ _ (ordinary_frame hb ha) 1 zero_le_one le_rfl hc x
    (zone_external hs hu' hz hx)
  have hm : mean (freeGraph hb (box N)) 1 (id ∘ place N (Wire.center s+z)) (box (3*t)) x =
      Weak.row (freeGraph hb (box N)) (place N (Wire.center s)) x z (3*t) / (box (3*t)).card := by
    simp only [mean,Weak.row,Function.comp_apply,id_eq,place,add_assoc]
  rw [hm] at ht
  simpa only [offset,sub_sub] using ht

/-- The actual identified block stays on the positive side of
the first coordinate for every window in the annular test. -/
theorem right_block (hs : 1 ≤ s) {u : ℕ} (hu : u ≤ s) {z : Site}
    (hz : z ∈ box (3*s)) :
    ∃ c : Site, ∃ r : ℕ, 1 ≤ r ∧ (∀ x ∈ right s N, x.val-c ∈ box r) ∧
      ∃ j : Fin 3, (30:ℤ)*r+u ≤ |c j-z j| := by
  refine ⟨Wire.center s,s,hs,fun _ hx => Weak.mem_right.mp hx,0,?_⟩
  have h₀ : z 0 ≤ (↑(3*s:ℕ):ℤ) := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz 0)).2
  rw [Wire.center,Pi.single_eq_same]
  exact le_trans (by omega) (le_abs_self _)

theorem Uniform.merged_trial (h : Uniform hb K N l t)
    (hs : 1 ≤ s) (hu : 4*(l*t) ≤ s) (hN : 44*s ≤ N) :
    Trial (mergedGraph hb s N) (mergedPos s N) (sample N) none
      ((left s N).image some) β K s t := by
  rw [mergedGraph,Weak.right_eq]
  apply trial_of_field
  intro z hz
  let v := Wire.center s - z
  let G := Ring.identify (freeGraph hb (box N)) (oneRoot (right s N))
  have hu' : l*t ≤ s := by omega
  have h₀ : 4*s ≤ N := by omega
  have hc : Linear.Clear (1 : ↥(box N) → ℝ) z (l*t) :=
    ⟨zero_le_one,le_rfl,fun _ hv => Cut.box_subset h₀ (zone_add hu' hz hv),fun _ _ => rfl⟩
  have hv : v ∉ box (l*t) := fun hm =>
    zone_remote hs hu' hz (x := Wire.center s) (by simp [mem_box_norm])
      (Cut.box_subset (Nat.le_succ _) hm)
  have hR (x : ↥(box N)) (hx : x ∈ right s N) : x.val-z ∉ box (l*t+1) :=
    zone_remote hs hu' hz (Weak.mem_right.mp hx)
  have ha (x : Option ↥(box N)) (hx : x ∈ (left s N).image some) :
      optionPos v z x ∉ box (l*t) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact zone_small hs hu hz (Weak.mem_left.mp hy)
  have ht := h.identified _ (right_nontrivial hs hN) _ _ _
    (identified_frame hb hv hR ha (right_block hs hu' (Finset.mem_filter.mp hz).1))
    1 zero_le_one le_rfl hc none hv
  have hp (u : Site) (hm : u ∈ box (3*t)) :
      oneRoot (right s N) (place N z u) = sample N (z+u) := by
    have he : (place N z u).val = z+u :=
      place_eq (fun _ hu => Cut.box_subset (by omega : 3*s ≤ N) (Weak.zone_mem hz hu)) _ hm
    have hh : (place N z u).val ∈ box (10*s) := by
      rw [he]
      exact Cut.box_subset (show 3*s ≤ 10*s by omega) (Weak.zone_mem hz hm)
    rw [← Weak.right_eq,Weak.right_some hs hh]
    simp only [sample,Function.comp_apply,place,zero_add]
  have hm : mean G 1 (oneRoot (right s N) ∘ place N z) (box (3*t)) none =
      Weak.row G (sample N) none z (3*t) / (box (3*t)).card := by
    rw [mean,Weak.row]
    refine congrArg (· / ((box (3*t)).card:ℝ)) (Finset.sum_congr rfl fun u hmem => ?_)
    exact congrArg (response G 1 none) (hp _ hmem)
  have he (x : Option ↥(box N)) : optionPos v z x = mergedPos s N x-z := by
    cases x <;> rfl
  rw [hm] at ht
  simpa only [he] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
