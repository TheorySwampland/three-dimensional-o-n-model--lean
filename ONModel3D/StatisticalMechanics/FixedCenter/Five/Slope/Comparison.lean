module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Good
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Difference

/-! The two conditional comparisons of centerstep/slope.md (4)–(5), including
the oscillation of their densities used in heat.md and velocity.md. All
constants are explicit functions of the common degree bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open Set Real
open Angular (slope)
open Split (Box base plus)

local notation "U" => Set.Icc (0 : ℝ) 1

/-- Common derivative bound in terms of the two mean shares and the visit tail. -/
def level (D : ℝ) (K : ℕ) (a b H : ℝ) : ℝ :=
  factor (ceiling D) K * (a - b + H + exp (-K))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {D : ℝ} {d x y w : V → ℝ}
  (h : Network u v J D) (hd : Box d)

include h hd

theorem plain_mono (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) (hxy : y ≤ x) (i : V) :
    mean d (base u v J d) y i ≤ mean d (base u v J d) x i :=
  (Slice.mk u v J D d i h hd).plain_gap hx hy hxy

theorem shift_mono (t : E → ℝ) (hw : w ∈ Icc 0 d) (i : V) :
    mean d (base u v J d) w i ≤ mean d (plus u v J t d) w i :=
  (Slice.mk u v J D d i h hd).shift_gap t hw

theorem plain_slope (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) (hxy : y ≤ x) (i : V) (K : ℕ) :
    |slope u v J 0 x i - slope u v J 0 y i| ≤
      lip D * (x i - y i) + ceiling D ^ 2 *
        level D K (mean d (base u v J d) x i) (mean d (base u v J d) y i) 0 / d i :=
  (Slice.mk u v J D d i h hd).ordinary_slope hx hy hxy K

theorem density_plain (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) (hxy : y ≤ x)
    (i : V) (K : ℕ) {r : ℝ} (hr : r ∈ U) :
    |density d (base u v J d) x i r - density d (base u v J d) y i r| ≤
      2 * ceiling D * level D K (mean d (base u v J d) x i) (mean d (base u v J d) y i) 0 :=
  (Slice.mk u v J D d i h hd).plain_difference hx hy hxy K hr

theorem density_shift (t : E → ℝ) (hw : w ∈ Icc 0 d) (i : V) {K : ℕ}
    (hk : D ^ 2 / 2 ≤ K) {r : ℝ} (hr : r ∈ U) :
    |density d (plus u v J t d) w i r - density d (base u v J d) w i r| ≤
      2 * ceiling D * level D K (mean d (plus u v J t d) w i)
        (mean d (base u v J d) w i) (high u v J t d w i K) := by
  let S := Slice.mk u v J D d i h hd
  exact (S.shifted_ratio t hw).density_difference (S.shifted_cut t hw hk) (S.shifted_approx t hw K) hr

theorem density_upper (t : E → ℝ) (hw : w ∈ Icc 0 d) (i : V) {K : ℕ}
    (hk : D ^ 2 / 2 ≤ K) {r s : ℝ} (hr : r ∈ U) (hs : s ∈ U) :
    density d (plus u v J t d) w i r ≤
      ceiling D ^ 2 * (density d (plus u v J t d) w i s +
        level D K (mean d (plus u v J t d) w i) (mean d (base u v J d) w i)
          (high u v J t d w i K) * r + high u v J t d w i K) := by
  let S := Slice.mk u v J D d i h hd
  exact (S.shifted_ratio t hw).density_upper (S.shifted_cut t hw hk) (S.shifted_approx t hw K) hr hs

theorem high_nonneg (t : E → ℝ) (hw : w ∈ Icc 0 d) (i : V) (K : ℕ) :
    0 ≤ high u v J t d w i K :=
  (Slice.mk u v J D d i h hd).high_nonneg t hw K

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
