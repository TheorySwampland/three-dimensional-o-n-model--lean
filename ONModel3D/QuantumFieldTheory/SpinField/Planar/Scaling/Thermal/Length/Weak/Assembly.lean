module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole

/-! Insert the smaller-box field tests at the two distinct endpoints.
Both use the same fixed radius ratio, chosen after the arm constant.
The pole is the unconditional finite-star estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical Filter NonGaussian NonGaussian.Bridge Arrival

variable {β H K : ℝ} {L s N : ℕ}

theorem ordinary_end (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s)
    (hH : 1 ≤ H) (hK : 0 ≤ K) (hL : 10 ≤ L)
    (hc : H^2 * slidingConstant ≤ (L:ℝ) + 4)
    (hN : box (10*s) ⊆ box N) (hr : ∀ z ∈ box (3*s), Wire.center s + z ∈ box N)
    (ha : Arm (freeGraph hb.1.le (box N)) (offset s N) (right s N) β H s)
    (hh : ∀ x : ↥(box N), x.val ∈ box (10*s) →
      Hit (freeGraph hb.1.le (box N)) (offset s N) (place N (Wire.center s)) x
        (right s N) β K L s)
    (x : Site) (hx : x ∈ box (10*s)) :
    Wire.oneEnd hb.1.le s N x * Wire.weight β s ≤ price K L *
      ∑ y ∈ box (3*s), freeResponse hb.1.le (box N) x (Wire.center s + y) := by
  let i : ↥(box N) := ⟨x,hN hx⟩
  have h := (ordinary_local hb.1.le hs (x := i) hx).uniform ha (hh i hx)
    hb hH hK hL hc le_rfl ordinary_test
  rw [ordinary_read _ hr i] at h
  rw [oneEnd_eq_fixed _ _ (hN hx)]
  exact h

theorem merged_end (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s)
    (hH : 1 ≤ H) (hK : 0 ≤ K) (hL : 10 ≤ L)
    (hc : H^2 * slidingConstant ≤ (L:ℝ) + 4) (hN : box (10*s) ⊆ box N)
    (ha : Arm (mergedGraph hb.1.le s N) (mergedPos s N) ((left s N).image some) β H s)
    (hh : Hit (mergedGraph hb.1.le s N) (mergedPos s N) (sample N) none
      ((left s N).image some) β K L s) :
    Wire.twoEnds hb.1.le s N * Wire.weight β s ≤
      price K L * ∑ x ∈ box (10*s), Wire.oneEnd hb.1.le s N x := by
  have h := (merged_local hb.1.le hs N).uniform ha hh hb hH hK hL hc
    (show 3*s ≤ 10*s by omega) merged_test
  rw [merged_read _ hs hN] at h
  rw [twoEnds_eq_fixed _ hs]
  exact h

/-- Local one-root event estimates, only on the interface cubes. -/
def Tests (K : ℝ) (L : ℕ) : Prop :=
  ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ s : ℕ, 1 ≤ s →
    ∀ᶠ N in atTop,
      Hit (mergedGraph (in_band hb).1.le s N) (mergedPos s N) (sample N) none
        ((left s N).image some) β K L s ∧
      ∀ x : ↥(box N), x.val ∈ box (10*s) →
        Hit (freeGraph (in_band hb).1.le (box N)) (offset s N) (place N (Wire.center s)) x
          (right s N) β K L s

theorem Tests.input (h : Tests K L) (hK : 0 ≤ K) (ht : Current.BoundedTwist) :
    Nonempty Wire.Input := by
  obtain ⟨H,hH,ha⟩ := arms ht
  obtain ⟨m,hm⟩ := exists_nat_gt (H^2 * slidingConstant)
  let l := max (max L 10) m
  have hl : 10 ≤ l := (le_max_right _ _).trans (le_max_left _ _)
  have hL : L ≤ l := (le_max_left _ _).trans (le_max_left _ _)
  have hc : H^2 * slidingConstant ≤ (l:ℝ) + 4 :=
    (hm.le.trans (Nat.cast_le.mpr (le_max_right _ _))).trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨c,hc',hp⟩ := Wire.pole_unconditional
  refine ⟨⟨c,price K l,hc',price_pos _ _,
    fun β hb s hs => (hp β hb s hs).frequently,?_,?_⟩⟩
  · intro β hb s hs
    filter_upwards [h β hb s hs,room s] with N hN hr
    exact merged_end (in_band hb) hs hH hK hl hc hr.1 (ha β (in_band hb) s hs N).2
      (hN.1.enlarge hL)
  · intro β hb s hs
    filter_upwards [h β hb s hs,room s] with N hN hr
    exact ordinary_end (in_band hb) hs hH hK hl hc hr.1 hr.2 (ha β (in_band hb) s hs N).1
      (fun x hx => (hN.2 x hx).enlarge hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
