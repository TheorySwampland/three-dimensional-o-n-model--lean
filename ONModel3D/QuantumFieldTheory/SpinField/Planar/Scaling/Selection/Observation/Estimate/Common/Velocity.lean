module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Mask

/-! The three box averages of the common lattice flow preserve the
flat regions needed by magnetic cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Cover
open Ward.Blur (wordField pairField half_layout word_room pair_room word_plateau
  pair_plateau word_far pair_far triple_le)

variable {ν : Law} {a : Spacing} {J m r n : ℕ} {s h A D : ℝ}

def total (J n : ℕ) (A D h : ℝ) :=
  max (wordFee n A D (2048*(J:ℝ)/h) (4/h) h) (pairFee A D (2048*(J:ℝ)/h) h)

theorem total_pos (hj : 4096 ≤ J) (n : ℕ) (hA : 0 < A) (hD : 0 < D) (hh : 0 < h) :
    0 < total J n A D h := by
  have : 0 < J := by omega
  exact (pairFee_pos hh hA hD (by positivity)).trans_le (le_max_right ..)

private theorem half_small (u : Sizes a s h m) {H : ℕ} (hu : H ≤ wordRadius a h) :
    a.val * ↑(H/2) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Nat.div_le_self H 2).trans hu))
    a.property.le).trans (u.word_bounds.2.trans u.unit)

theorem Magnetic.word_fits (g : Magnetic ν A) (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hD : 0 < D) (hj : 4096 ≤ J) (hm : 16*J ≤ m)
    (u : Sizes a s h m) (hr : 3*r ≤ m) {x : Fin n → Site} (l : Fin n → Fin 2)
    (p : Layout m (wordRadius a h) (horizon a s) x)
    (hx : ∀ i, a.val * ‖x i‖ ≤ 1/h) :
    Fits ν a m (horizon a s) J D (total J n A D h) (wordField a h r)
      l x (Singular.word ν n a l) := by
  have hh := u.positive.trans_le u.fixed
  have hK : 1 ≤ 4/h := (one_le_div hh).mpr (u.unit.trans (by norm_num))
  have h₁ (i) : a.val * ‖x i‖ ≤ (4/h)/4 := (hx i).trans_eq (by ring)
  have hp := half_layout p u.cells (word_room u)
  have ha := half_small u (le_refl _)
  refine ⟨_,4/h,maskSize n h (4/h),hp,ha,word_plateau p hr,word_far p hr,
    hK,h₁,maskSize_one hh hK n,?_,?_⟩
  · exact fun _ _ hz i j => triple_le hr fun _ hw => u.word_shift p h₁ hz i j hw
  have : 0 < J := by omega
  refine (g.word hν hA hD hh hK (by positivity) hp hj hm ha (u.word_half_cost p hj hm) l).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (add_nonneg
    ((NonGaussian.Mesh.input_of_free hν).positive n l x) (pow_nonneg (Singular.unit_pos hν a).le _))

theorem Magnetic.pair_fits (g : Magnetic ν A) (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hj : 4096 ≤ J) (hm : 16*J ≤ m)
    (u : Sizes a s h m) (hr : 3*r ≤ m) {x : Fin 2 → Site} (n : ℕ) (l : Fin 2 → Fin 2)
    (p : Layout m (pairRadius a h x) (horizon a s) x)
    (hd : s/4 < a.val * dist (x 1) (x 0)) :
    Fits ν a m (horizon a s) J D (total J n A D h) (pairField a h r)
      l x (Singular.pair ν 2 a l) := by
  let K := 4 * Singular.growth a 1 x
  obtain ⟨hK,hx,hk⟩ := position a x
  have hh := u.positive.trans_le u.fixed
  have hp := half_layout p u.cells (pair_room u hd)
  have ha := half_small u (show pairRadius a h x ≤ wordRadius a h from min_le_left ..)
  refine ⟨_,K,maskSize 2 h K,hp,ha,pair_plateau p u.outer hr,pair_far p u.outer hr,
    hK,hx,maskSize_one hh hK 2,?_,?_⟩
  · exact fun _ _ hz i j => triple_le hr fun _ hw => u.pair_shift p hx hz i j hw
  have hQ : 1 ≤ 2048*(J:ℝ)/h := (one_le_div hh).mpr
    (by linarith only [u.unit,show (4096:ℝ) ≤ J by exact_mod_cast hj])
  refine (g.pair hν hA hh hK hQ hk hp hj hm ha (u.pair_half_cost p hj hm) l).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg
    (mul_nonneg ((NonGaussian.Mesh.input_of_free hν).positive 2 l x) (Singular.profile_nonneg a 2 x))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Singular.growth_nonneg a 2 x)) (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
