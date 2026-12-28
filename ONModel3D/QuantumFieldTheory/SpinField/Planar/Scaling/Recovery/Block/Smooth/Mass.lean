module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Mass

/-! # A lower bound on the number of sampled lattice sites

The core of each bump is a translated lattice box. Its inclusion
in the enlarged board uses the physical size of the compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth.Cover

open Critical QFTInfra.Foundation
open Recovery.Smooth (distance volume volume_pos board)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

variable {U W : Set (Point 2)} {K : ℕ} {ι : Type} {r : ℝ} {a : Spacing}
    (T : Cover U W K ι r)

def sample (a : Spacing) (i : ι) (x : Site) : ℝ := T.test i (location a x)

def mass (a : Spacing) (i : ι) : ℝ := ∑ x ∈ board (fine K a), T.sample a i x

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
  have hd : D ⊆ board (fine K a) := by
    intro x hx
    exact on_board (T.output i _ (Metric.closedBall_subset_closedBall (half_le_self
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth.Cover
end
