module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Final

/-! Test a wired face on the finitely many dyadic records involved at
the inner scale. For each temperature the containing box can be taken
large enough to handle all faces simultaneously. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire

open Critical Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open Ring.Patch (oneRoot)
open Exclusion.Wall.Response.Vector.Face (Index piece location many far inner_root)
open Length
open Length.Weak (left mem_left mergedPos Trial OnPeak trial_of_field)
open Length.Remote (Uniform optionPos identified_in_box zone_add zone_remote zone_small)
open Arrival (place place_eq)
open Current.Twist.Row.Jump (mean)

variable {β K M : ℝ} {N R l t L : ℕ} {hβ : 0 ≤ β}

theorem trial (h : Uniform hβ K N L t) (hl : 1 ≤ l) (hu : 4*(L*t) ≤ l)
    (hr : l ≤ R) (hN : 66*R ≤ N) (j : Index) :
    Trial (block hβ (piece R N j)) (mergedPos l N) (Weak.sample N) none
      ((left l N).image some) β K l t := by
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
    (identified_in_box hβ hv ha hgeo) 1 zero_le_one le_rfl hc none hv
  have hp (u : Site) (hmem : u ∈ box (3*t)) :
      oneRoot (piece R N j) (place N z u) = Weak.sample N (z+u) := by
    have he : (place N z u).val = z+u :=
      place_eq (fun _ h => Cut.box_subset (by omega : 3*l ≤ N) (Weak.zone_mem hz h)) _ hmem
    have hh : (place N z u).val ∈ box (64*R-1) := by
      rw [he]
      exact Cut.box_subset (by omega : 3*l ≤ 64*R-1) (Weak.zone_mem hz hmem)
    rw [inner_root (far (hl.trans hr) N j) hh]
    simp only [Weak.sample,Function.comp_apply,place,zero_add]
  let G := block hβ (piece R N j)
  have hmean : mean G 1 (oneRoot (piece R N j) ∘ place N z) (box (3*t)) none =
      Weak.row G (Weak.sample N) none z (3*t) / (box (3*t)).card := by
    rw [mean,Weak.row]
    refine congrArg (· / ((box (3*t)).card:ℝ)) (Finset.sum_congr rfl fun u hmem => ?_)
    exact congrArg (response G 1 none) (hp _ hmem)
  rw [show G = Ring.identify (freeGraph hβ (box N)) (oneRoot (piece R N j)) from rfl] at hmean
  have he (x : Option ↥(box N)) : optionPos v z x = mergedPos l N x-z := by cases x <;> rfl
  rw [hmean] at ht
  simpa only [he,block] using ht

theorem tested (hp : Length.Remote.Peaks K M L) (hL : 1 ≤ L)
    (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (hl : 1 ≤ l) (hr : l ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Index,
      OnPeak (block (in_band hb).1.le (piece R N j)) (mergedPos l N) (Weak.sample N) none
        ((left l N).image some) β K M (4*L) l := by
  have he : ∀ᶠ N in atTop, ∀ i ≤ l, Weak.Peak β i →
      M < Weak.quotient β (2^i) → Uniform (in_band hb).1.le K N L (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic l)).mpr fun i _ => ?_
    by_cases h : Weak.Peak β i ∧ M < Weak.quotient β (2^i)
    · exact (hp ⟨β,hb⟩ i h.1 h.2).mono fun _ hu _ _ => hu
    exact Eventually.of_forall fun _ ha hb' => (h ⟨ha,hb'⟩).elim
  filter_upwards [he,eventually_ge_atTop (66*R)] with N hN hN' j i hi h₁ h₂
  have hu : i ≤ l :=
    (Nat.lt_two_pow_self (n := i)).le.trans ((Nat.le_mul_of_pos_left _
      (show 0 < 4*L by omega)).trans hi)
  exact trial (hN i hu h₁ h₂) hl (by rwa [← mul_assoc]) hr hN' j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire
end
