module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Point

/-! Identify sites in the two test windows. These equalities do
not require extra room outside the containing graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Arrival

variable {β H K M : ℝ} {s L N : ℕ}

theorem recover_place (y : ↥(box N)) :
    place N (Wire.center s) (offset s N y) = y := by
  have he : Wire.center s + offset s N y = y.val := by unfold offset; abel
  rw [place, dite_eq_left (show Wire.center s + offset s N y ∈ box N by
    rw [he]; exact y.property)]
  exact Subtype.ext he

theorem recover_sample (hs : 1 ≤ s) (y : Option ↥(box N))
    (hy : mergedPos s N y ∈ box (3*s)) : sample N (mergedPos s N y) = y := by
  cases y with
  | none =>
    change Wire.center s ∈ box (3*s) at hy
    rw [mem_box_norm,center_norm] at hy
    push_cast at hy
    linarith only [hy,show 0 < (s:ℝ) from Nat.cast_pos.mpr hs]
  | some i =>
    change some (place N 0 i.val) = some i
    rw [place,dite_eq_left (show 0+i.val ∈ box N by simp)]
    exact congrArg some (Subtype.ext (zero_add _))

theorem ordinary_peak (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s)
    (hH : 0 < H) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 16 ≤ L)
    (hc : H^2 * slidingConstant ≤ L)
    (hN : box (10*s) ⊆ box N) (hr : ∀ z ∈ box (3*s), Wire.center s + z ∈ box N)
    (ha : Arm (freeGraph hb.1.le (box N)) (offset s N) (right s N) β H s)
    (hh : ∀ x : ↥(box N), x.val ∈ box (10*s) →
      OnPeak (freeGraph hb.1.le (box N)) (offset s N) (place N (Wire.center s)) x
        (right s N) β K M L s)
    (x : Site) (hx : x ∈ box (10*s)) :
    Wire.oneEnd hb.1.le s N x * Wire.weight β s ≤ bound H K M L *
      ∑ y ∈ box (3*s), freeResponse hb.1.le (box N) x (Wire.center s + y) := by
  let i : ↥(box N) := ⟨x,hN hx⟩
  have h := (ordinary_local hb.1.le hs (x := i) hx).select ha (hh i hx)
    hb hH hK hM hL hc le_rfl (fun y _ => recover_place y)
  rw [ordinary_read _ hr i] at h
  rw [oneEnd_eq_fixed _ _ (hN hx)]
  exact h

theorem merged_peak (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s)
    (hH : 0 < H) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 16 ≤ L)
    (hc : H^2 * slidingConstant ≤ L) (hN : box (10*s) ⊆ box N)
    (ha : Arm (mergedGraph hb.1.le s N) (mergedPos s N) ((left s N).image some) β H s)
    (hh : OnPeak (mergedGraph hb.1.le s N) (mergedPos s N) (sample N) none
      ((left s N).image some) β K M L s) :
    Wire.twoEnds hb.1.le s N * Wire.weight β s ≤
      bound H K M L * ∑ x ∈ box (10*s), Wire.oneEnd hb.1.le s N x := by
  have h := (merged_local hb.1.le hs N).select ha hh hb hH hK hM hL hc
    (show 3*s ≤ 10*s by omega) (recover_sample hs)
  rw [merged_read _ hs hN] at h
  rw [twoEnds_eq_fixed _ hs]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
