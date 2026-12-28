module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume

/-! Monotonicity in the outer volume and one-root trials on
individual patches. Each merged endpoint now lies in one small
box, separated from the whole test window by a fixed margin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Ring.Patch (oneRoot fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left mergedPos center_norm)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {l m N : ℕ} {H : ℝ}

open Remote (Uniform optionPos identified_in_box zone_add zone_remote zone_small)
open Arrival (place place_eq)
open Weak (Trial trial_of_field row sample)
open Current.Twist.Row.Jump (mean)
open Ring.Patch (inclusion)
variable {K : ℝ} {s t L : ℕ}

private def optionInclusion {S T : Finset Site} (h : S ⊆ T) : Option ↥S ↪ Option ↥T where
  toFun := Option.map (inclusion h)
  inj' := by rintro (_|x) (_|y) he <;> simp_all

private theorem identify_le {u v : ℕ} (huv : u ≤ v)
    {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    (π : ↥(box u) → I) (ρ : ↥(box v) → J) (ι : I ↪ J)
    (hπ : ∀ x, ρ (inclusion (Cut.box_subset huv) x) = ι (π x))
    {S : Finset I} {T : Finset J} (hs : ∀ x ∈ S, ι x ∈ T) (x : I) :
    fixed (Ring.identify (freeGraph betaChi_pos.le (box u)) π) x S ≤
      fixed (Ring.identify (freeGraph betaChi_pos.le (box v)) ρ) (ι x) T := by
  let κ := inclusion (XY.Current.internal_mono (Cut.box_subset huv))
  refine Weak.fixed_embedding _ _ ι κ ?_ ?_ (fun _ => le_rfl) hs x
  · exact fun a => hπ ((freeGraph betaChi_pos.le (box u)).left a)
  · exact fun a => hπ ((freeGraph betaChi_pos.le (box u)).right a)

theorem score_mono (l m : ℕ) : Monotone (score l m) := by
  intro u v huv
  let h := Cut.box_subset huv
  let e := inclusion h
  let ι := optionInclusion h
  have hπ (x : ↥(box u)) :
      oneRoot (outside m v) (e x) = ι (oneRoot (outside m u) x) := by
    have he : e x ∈ outside m v ↔ x ∈ outside m u := by rw [outside_iff,outside_iff]; rfl
    by_cases hx : x ∈ outside m u
    · rw [oneRoot,oneRoot,ite_eq_left hx,ite_eq_left (he.mpr hx)]
      rfl
    rw [oneRoot,oneRoot,ite_eq_right hx,ite_eq_right (mt he.mp hx)]
    rfl
  unfold score
  rw [tau_eq_fixed,tau_eq_fixed]
  refine identify_le huv (oneRoot (outside m u)) (oneRoot (outside m v)) ι hπ
    (S := (left l u).image some) (T := (left l v).image some) ?_ none
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have hy : x.val ∈ box l := mem_left.mp hx
    have hx' : e x ∈ left l v := mem_left.mpr hy
    exact Finset.mem_image_of_mem some hx'

namespace Face

variable {R : ℕ}

theorem trial (h : Uniform betaChi_pos.le K N L t)
    (hl : 1 ≤ l) (hu : 4*(L*t) ≤ l) (hr : l ≤ R) (hN : 66*R ≤ N) (j : Index) :
    Trial (block (piece R N j)) (mergedPos l N) (sample N) none
      ((left l N).image some) betaChi K l t := by
  apply trial_of_field
  intro z hz
  let v := Wire.center l - z
  have hu' : L*t ≤ l := by omega
  have hc : Linear.Clear (1 : ↥(box N) → ℝ) z (L*t) :=
    ⟨zero_le_one,le_rfl,fun _ hx => Cut.box_subset (by omega : 4*l ≤ N)
      (zone_add hu' hz hx),fun _ _ => rfl⟩
  have hv : v ∉ box (L*t) := fun hx =>
    zone_remote hl hu' hz (x := Wire.center l) (by simp [mem_box_norm])
      (Cut.box_subset (Nat.le_succ _) hx)
  have hz' : z ∈ box (3*R) :=
    Cut.box_subset (by omega : 3*l ≤ 3*R) (Finset.mem_filter.mp hz).1
  have hgeo := location (hl.trans hr) hz' (hu'.trans hr) N j
  have ha (x : Option ↥(box N)) (hx : x ∈ (left l N).image some) :
      optionPos v z x ∉ box (L*t) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact zone_small hl hu hz (mem_left.mp hy)
  have ht := h.identified _ (many (hl.trans hr) hN j) _ _ _
    (identified_in_box betaChi_pos.le hv ha hgeo) 1 zero_le_one le_rfl hc none hv
  have hp (u : Site) (hmem : u ∈ box (3*t)) :
      oneRoot (piece R N j) (place N z u) = sample N (z+u) := by
    have he : (place N z u).val = z+u :=
      place_eq (fun _ h => Cut.box_subset (by omega : 3*l ≤ N) (Weak.zone_mem hz h)) _ hmem
    have hh : (place N z u).val ∈ box (64*R-1) := by
      rw [he]
      exact Cut.box_subset (by omega : 3*l ≤ 64*R-1) (Weak.zone_mem hz hmem)
    rw [inner_root (far (hl.trans hr) N j) hh]
    simp only [sample,Function.comp_apply,place,zero_add]
  let G := Ring.identify (freeGraph betaChi_pos.le (box N)) (oneRoot (piece R N j))
  have hmean : mean G 1 (oneRoot (piece R N j) ∘ place N z) (box (3*t)) none =
      Weak.row G (sample N) none z (3*t) / (box (3*t)).card := by
    rw [mean,Weak.row]
    refine congrArg (· / ((box (3*t)).card:ℝ)) (Finset.sum_congr rfl fun u hmem => ?_)
    exact congrArg (response G 1 none) (hp _ hmem)
  have he (x : Option ↥(box N)) : optionPos v z x = mergedPos l N x-z := by
    cases x <;> rfl
  rw [hmean] at ht
  simpa only [he,block,G] using ht

end Face

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
