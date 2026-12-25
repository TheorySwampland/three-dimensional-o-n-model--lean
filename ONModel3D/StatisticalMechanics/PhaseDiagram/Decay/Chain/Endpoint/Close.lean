module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Joined
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Toll

/-! Two double labels at a small distance `ρ` cost the square of the loss, whose integral over
the position of one of them is at most a multiple of `√ρ`, also when they read one site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (corner)
open Decay.Far (loss loss_nonneg loss_square_sum)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_sub radius_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

/-- The loss of two labels at the sites of `y` and `z`. -/
def closeLoss (L R : ℕ) (y z : Space) : ℝ := loss (L * R) (max 1 (radius (corner R y - corner R z))) ^ 2

theorem loss_rescale {X T d : ℕ} (hT : 1 ≤ T) :
    loss X d = ((X:ℝ) / T) ^ (5 / 4 : ℝ) * loss T d := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [loss,loss,← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

theorem close_radius {R : ℕ} (hR : 1 ≤ R) {y z : Space} {ρ : ℝ} (h : ‖y - z‖ < ρ) :
    (radius (corner R y - corner R z) : ℝ) ≤ ρ * R + 4 := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 := norm_site_le hR (corner R y - corner R z)
  rw [radius_sub,dist_eq_norm]
  refine h1.trans ?_
  have h2 : ‖Tensor.point R (corner R y - corner R z)‖ ≤ ρ + 4 / R := by
    rw [Tensor.point_sub]
    have h3 := Tensor.norm_corner_le hR y
    have h4 := Tensor.norm_corner_le hR z
    calc _ = ‖(Tensor.point R (corner R y) - y) - (Tensor.point R (corner R z) - z) + (y - z)‖ := by
          congr 1; abel
      _ ≤ 2 / R + 2 / R + ‖y - z‖ := (norm_add_le _ _).trans (add_le_add_left
          ((norm_sub_le _ _).trans (add_le_add h3 h4)) _)
      _ ≤ _ := by
          have : (4:ℝ) / R = 2 / R + 2 / R := by ring
          linarith
  calc _ ≤ (ρ + 4 / R) * R := by gcongr
    _ = _ := by field_simp

theorem close_mass {L : ℕ} (hL : 1 ≤ L) : ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ R : ℕ in atTop,
    ∀ y : Space, ∫ z, (if ‖y - z‖ < ρ then closeLoss L R y z else 0) ≤ C * √ρ := by
  obtain ⟨C,hC,h1⟩ := loss_square_sum
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨2 * C * L ^ 2 * √L,by positivity,fun ρ hρ => ?_⟩
  obtain ⟨R₀,hR₀⟩ := exists_nat_ge (4 / ρ)
  filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR y
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hρR : 4 ≤ ρ * R := by
    have h2 : 4 / ρ ≤ (R:ℝ) := hR₀.trans (by exact_mod_cast (le_max_left _ _).trans hR)
    rwa [div_le_iff₀' hρ] at h2
  let T := ⌈2 * ρ * R⌉₊
  have hT1 : (2 * ρ * R : ℝ) ≤ T := Nat.le_ceil _
  have hT2 : (T:ℝ) < 2 * ρ * R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT : 1 ≤ T := by
    have : (1:ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  let g (v : Site) : ℝ := loss (L * R) (max 1 (radius v)) ^ 2
  let f (u : Site) : ℝ := if radius (corner R y - u) ≤ T then g (corner R y - u) else 0
  let e : Site ↪ Site := (Equiv.subLeft (corner R y)).toEmbedding
  let B : Finset Site := (box T).map e
  have hfB : ∀ u ∉ B, f u = 0 := fun u hu => by
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hu
    exact Finset.mem_map.mpr ⟨corner R y - u,radius_le.mp h,by simp [e]⟩
  have h2 := Tensor.sum_eq_integral hR1 hfB
  have h3 : ∑ u ∈ B, f u = ∑ v ∈ box T, g v := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [f,e,Equiv.coe_toEmbedding,Equiv.subLeft_apply,sub_sub_cancel]
    exact ite_eq_left (radius_le.mpr hv)
  have hg (v : Site) : 0 ≤ g v := sq_nonneg _
  have h4 : ∑ v ∈ box T, g v ≤ ((((L * R : ℕ) : ℝ) / T) ^ (5 / 4 : ℝ)) ^ 2 * (C * (T:ℝ) ^ 3) := by
    calc _ ≤ ∑ v ∈ box (2 * T), g v := Finset.sum_le_sum_of_subset_of_nonneg
          (Ratio.box_mono (by omega)) fun v _ _ => hg v
      _ = ((((L * R : ℕ) : ℝ) / T) ^ (5 / 4 : ℝ)) ^ 2 *
          ∑ v ∈ box (2 * T), loss T (max 1 (radius v)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [g]
          rw [loss_rescale hT,mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1 T hT) (sq_nonneg _)
  have hX : (0:ℝ) < ((L * R : ℕ) : ℝ) := by
    push_cast
    positivity
  set X : ℝ := ((L * R : ℕ) : ℝ) with hXdef
  have h5 : ((X / T) ^ (5 / 4 : ℝ)) ^ 2 * (T:ℝ) ^ 3 = X ^ 2 * √(X * T) := by
    have ha : 0 < X / T := by positivity
    have h6 : ((X / T) ^ (5 / 4 : ℝ)) ^ 2 = (X / T) ^ 2 * √(X / T) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ha.le,Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_add ha]
      norm_num
    have h7 : √(X * T) = √(X / T) * T := by
      rw [show X * T = X / T * (T:ℝ) ^ 2 by field_simp,Real.sqrt_mul ha.le,Real.sqrt_sq hT'.le]
    rw [h6,h7]
    field_simp
  have h8 : √(X * T) ≤ 2 * R * (√L * √ρ) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),hXdef]
    push_cast
    have : (T:ℝ) ≤ 4 * ρ * R := by linarith
    calc (L:ℝ) * R * T ≤ L * R * (4 * ρ * R) := by gcongr
      _ = _ := by ring
  have h9 : ∑ u ∈ B, f u ≤ 2 * C * L ^ 2 * √L * √ρ * (R:ℝ) ^ 3 := by
    rw [h3]
    refine h4.trans ?_
    calc _ = C * (((X / T) ^ (5 / 4 : ℝ)) ^ 2 * (T:ℝ) ^ 3) := by ring
      _ = C * (X ^ 2 * √(X * T)) := by rw [h5]
      _ ≤ C * (X ^ 2 * (2 * R * (√L * √ρ))) := by gcongr
      _ = _ := by
          rw [hXdef]
          push_cast
          ring
  have hpos : 0 < ∑ u ∈ B, f u := by
    rw [h3]
    refine Finset.sum_pos' (fun v _ => hg v) ⟨0,radius_le.mp (by simp [radius]),?_⟩
    have : 0 < loss (L * R) (max 1 (radius (0 : Site))) := Real.rpow_pos_of_pos (by
      rw [← hXdef]
      positivity) _
    exact pow_pos this 2
  have h10 : 0 < ∫ z, f (corner R z) := by
    rw [h2] at hpos
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos
  have h11 : ∫ z, (if ‖y - z‖ < ρ then closeLoss L R y z else 0) ≤ ∫ z, f (corner R z) := by
    refine integral_mono_of_nonneg (.of_forall fun z => ?_) (.of_integral_ne_zero h10.ne')
      (.of_forall fun z => ?_)
    · change 0 ≤ if ‖y - z‖ < ρ then closeLoss L R y z else 0
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    · change (if ‖y - z‖ < ρ then closeLoss L R y z else 0) ≤ f (corner R z)
      split_ifs with h12
      · have h13 : radius (corner R y - corner R z) ≤ T := by
          have h14 := close_radius hR1 h12
          have : (radius (corner R y - corner R z) : ℝ) ≤ T := by linarith
          exact_mod_cast this
        simp only [f,h13,ite_true]
        exact le_rfl
      · simp only [f]
        split_ifs
        · exact hg _
        · exact le_rfl
  refine h11.trans ?_
  rw [h2] at h9
  exact le_of_mul_le_mul_left (h9.trans_eq (by ring)) (by positivity : (0:ℝ) < (R:ℝ) ^ 3)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
