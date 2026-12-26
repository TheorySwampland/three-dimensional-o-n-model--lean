module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Choice

/-! Summing the dyadic relative volumes in each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset

variable {A ε b δ : ℝ} {R r k f m : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- Total weight of the possible dyadic factors, with an extra terminal
projection allowed. -/
def factor (δ : ℝ) : ℝ := 1 + (2:ℝ)^δ / ((2:ℝ)^δ - 1)

theorem factor_pos (hδ : 0 < δ) : 0 < factor δ := by
  have := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hδ)
  unfold factor
  positivity

theorem geometric (hδ : 0 < δ) (hR : 1 ≤ R) (hm : 2^m ≤ R) :
    ∑ n ∈ range m, (((2^n*2:ℕ):ℝ) / R)^δ ≤ (2:ℝ)^δ / ((2:ℝ)^δ-1) := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  let x := (2:ℝ)^δ
  have hx : 1 < x := Real.one_lt_rpow (by norm_num) hδ
  have he (n : ℕ) :
      (((2^n*2:ℕ):ℝ) / R)^δ = (x / (R:ℝ)^δ) * x^n := by
    push_cast
    rw [Real.div_rpow (by positivity) hr.le, Real.mul_rpow (by positivity) (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (n:ℝ),
      Real.rpow_mul_natCast (by norm_num)]
    unfold x
    ring
  have h : x^m ≤ (R:ℝ)^δ := by
    unfold x
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm δ, Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hδ.le
  simp_rw [he, ← mul_sum, geom_sum_eq hx.ne']
  rw [mul_div_assoc', div_mul_eq_mul_div, div_div]
  have hp : 0 < x-1 := by linarith
  change x * (x^m - 1) / ((R:ℝ)^δ * (x-1)) ≤ x / (x-1)
  exact (div_le_div_iff₀ (by positivity) hp).mpr (by
    rw [mul_assoc x _ (x-1)]
    gcongr
    linarith)

theorem Mesh.sum_scale (M : Mesh A R r p ε) (T : Finset (Fin f)) (l : Fin f → Fin M.B)
    (hδ : 0 < δ) (e) : ∑ n ∈ M.choices T l e, ((M.scale T l e n:ℝ)/R)^δ ≤ factor δ := by
  have hu := (M.initial_le T l e).trans M.scales.W_le
  let X := (Finset.range (M.depth T l e)).image Nat.succ
  have hs : ∑ n ∈ X, ((M.scale T l e n:ℝ)/R)^δ ≤ (2:ℝ)^δ / ((2:ℝ)^δ-1) := by
    unfold X
    rw [sum_image Nat.succ_injective.injOn]
    exact geometric hδ M.scales.radius ((M.depth_eq _ _ _).le.trans hu)
  unfold choices factor
  split
  · rw [sum_insert (show 0 ∉ X by simp [X])]
    exact add_le_add (Real.rpow_le_one (by positivity)
      ((div_le_one (Nat.cast_pos.mpr M.scales.radius)).mpr (Nat.cast_le.mpr hu)) hδ.le) hs
  · exact hs.trans (le_add_of_nonneg_left zero_le_one)

theorem Basis.sum_volume (P : Basis M k b) (T : Finset (Fin f)) (l : Fin f → Fin M.B)
    (hδ : 0 < δ) : ∑ z : M.Choice T l, (P.band T l z).volume^δ ≤ (factor δ)^f := by
  simp only [Band.volume_pow, band]
  rw [sum_coe_sort (Fintype.piFinset (M.choices T l)) (fun z =>
    ∏ e, ((M.scale T l e (z e):ℝ)/R)^δ), ← prod_univ_sum (M.choices T l)
      (fun e n => ((M.scale T l e n:ℝ)/R)^δ)]
  simpa using prod_le_prod₀ (s := (univ : Finset (Fin f)))
    (fun e _ => show 0 ≤ ∑ n ∈ M.choices T l e, ((M.scale T l e n:ℝ)/R)^δ by positivity)
    (fun e _ => M.sum_scale T l hδ e)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
