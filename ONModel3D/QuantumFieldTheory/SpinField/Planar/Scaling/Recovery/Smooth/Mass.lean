module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ShiftedBox

/-!
# Uniform bounds for the sampled windows

Each window contains a translated integer box on which it equals one.
The number of sites in any cluster of diameter eight radii is bounded
by a fixed multiple of that lower bound, independently of the spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

variable {ι : Type} {r : ℝ} {a : Spacing}

def volume (a : Spacing) (r : ℝ) : ℝ := (r/4 / a.val)^3

theorem volume_pos (a : Spacing) (hr : 0 < r) : 0 < volume a r :=
  pow_pos (div_pos (by positivity) a.property) _

theorem cluster_card (ha : a.val ≤ r/4) (D : Finset Site)
    (hD : ∀ x ∈ D, ∀ y ∈ D, dist (location a x) (location a y) ≤ 8*r) :
    (D.card : ℝ) ≤ 1000000 * volume a r := by
  have hp : 0 < a.val := a.property
  have hr : 0 < r := by linarith only [hp,ha]
  rcases D.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (volume_pos a hr).le
  let n := ⌈8*r / a.val⌉₊
  have hs : D.card ≤ (box n).card := by
    refine Finset.card_le_card_of_injOn (fun y => y-x) ?_ (fun _ _ _ _ e => sub_left_injective e)
    intro y hy
    have h := hD y hy x hx
    rw [distance] at h
    rw [Finset.mem_coe, mem_box_norm, ← dist_eq_norm]
    exact ((le_div_iff₀' hp).mpr h).trans (Nat.le_ceil _)
  have hb : (2:ℝ)*n+1 ≤ 100 * (r/4 / a.val) := by
    have he : (n:ℝ) < 8*r/a.val+1 := Nat.ceil_lt_add_one (by positivity)
    apply le_of_mul_le_mul_right _ hp
    have hu := (sub_lt_iff_lt_add.mpr he : (n:ℝ)-1 < 8*r/a.val)
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
    linarith only [(lt_div_iff₀ hp).mp hu,ha,hp]
  rw [box_card] at hs
  have hc : (D.card : ℝ) ≤ (2 * (n:ℝ) + 1)^3 := by exact_mod_cast hs
  refine hc.trans ((pow_le_pow_left₀ (by positivity) hb 3).trans_eq ?_)
  rw [mul_pow,volume]
  norm_num

namespace Cover

variable (T : Cover ι r)

def sample (a : Spacing) (i : ι) (x : Site) : ℝ := T.test i (location a x)

def mass (a : Spacing) (i : ι) : ℝ := ∑ x ∈ board a, T.sample a i x

theorem sample_mem (i : ι) (x : Site) : T.sample a i x ∈ Set.Icc (0:ℝ) 1 :=
  T.bound _ _

theorem mass_lower (ha : a.val ≤ r/4) (i : ι) : volume a r ≤ T.mass a i := by
  let p := T.point i
  let u := translationSite a.val p
  let n := ⌊r/4 / a.val⌋₊
  let D := (box n).image (u + ·)
  have hcore (x) (hx : x ∈ D) : location a x ∈ Metric.closedBall p (r/2) := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    have hp : dist (location a u) p ≤ a.val := by
      rw [dist_eq_norm]
      exact norm_latticePoint_translationSite_sub_le a.property p
    have hV : dist (location a (u+v)) (location a u) ≤ r/4 := by
      rw [distance,dist_eq_norm,add_sub_cancel_left]
      have hr := T.positive
      exact (le_div_iff₀' a.property).mp ((mem_box_norm.mp hv).trans
        (Nat.floor_le (div_nonneg (by positivity) a.property.le)))
    rw [Metric.mem_closedBall]
    exact (dist_triangle _ (location a u) _).trans
      ((add_le_add hV (hp.trans ha)).trans_eq (by ring))
  have hd : D ⊆ board a := by
    intro x hx
    exact on_board (T.inside i (Metric.closedBall_subset_closedBall (half_le_self
      T.positive.le) (hcore x hx)))
  have hc : D.card = (box n).card := Finset.card_image_of_injective _ (add_right_injective u)
  have hv : volume a r ≤ (D.card : ℝ) := by
    rw [hc,volume]
    have hp : 0 < a.val := a.property
    have hr := T.positive
    exact (pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le 3).trans
      (by exact_mod_cast succ_cube_le_card_box n)
  refine hv.trans ?_
  have he : (∑ x ∈ D, T.sample a i x) = D.card := by
    unfold sample
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun x hx => T.core i _ (hcore x hx)), Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hd (fun x _ _ => (T.sample_mem _ _).1)

theorem mass_pos (ha : a.val ≤ r/4) (i : ι) : 0 < T.mass a i :=
  (volume_pos a T.positive).trans_le (T.mass_lower ha i)

end Cover

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end
