module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Family
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Wick comparison controls the orbit of each finite word. The exact
radial pairing then yields contraction of arbitrary finite combinations.
At scale one the generator is positive as a quadratic form. -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

theorem contraction (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (a : ι → Word) (c : ι → ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ‖combine a c (orbit G Δ t)‖ ≤ ‖combine a c (vector G Δ)‖ := by
  let u := fun r => combine a c (orbit G Δ r)
  have hu : u 1 = combine a c (vector G Δ) := by simp [u]
  have he : ∀ i, ∃ C, ∀ r, 0 < r → r ≤ 1 → ‖orbit G Δ r (a i)‖ ≤ C :=
    fun i => hb _ (a i).label _ (a i).good
  choose C hC using he
  have hB : ∃ B, ∀ r, 0 < r → r ≤ 1 → ‖u r‖^2 ≤ B * r^(0:ℝ) := by
    refine ⟨(∑ i, ‖c i‖ * C i)^2, fun r hr hr' => ?_⟩
    rw [Real.rpow_zero, mul_one]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    exact Finset.sum_le_sum fun i _ => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hC i r hr hr') (norm_nonneg _))

  have hS (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : ‖u r‖^2 = ⟪u 1,u (r*r)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hu]
    exact combine_inner hc a c a c hr hr' hr hr'
  have h := growth u 0 hB hS ht ht'
  rw [Real.rpow_zero,mul_one,hu] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem energy_deriv (Δ : ℝ) (n : ℕ) :
    HasDerivAt (energy Δ n) ((n:ℝ)*Δ) 1 := by
  have hd := (hasDerivAt_id' (1:ℝ)).rpow_const (p := (n:ℝ)*Δ) (Or.inl one_ne_zero)
  rw [Real.one_rpow, one_mul, mul_one] at hd
  exact hd.congr_of_eventuallyEq ((show ∀ᶠ t : ℝ in 𝓝 1, 0 < t from Ioi_mem_nhds one_pos).mono fun _ ht => energy_eq Δ n ht)

theorem orbit_deriv (hc : G.IsConformal (fun _ => Δ)) (x : Word) :
    HasDerivAt (fun t => orbit G Δ t x) (Word.D G Δ x) 1 := by
  have hx : HasDerivAt (fun t : ℝ => t • x.point) x.point 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const x.point
  have hs : HasFDerivAt (state G Δ x.label) (fderiv ℝ (state G Δ x.label) x.point)
      ((1:ℝ) • x.point) := by
    rw [one_smul]
    exact state_deriv hc x.label x.good
  have he := (energy_deriv Δ x.length).fun_smul (hs.comp_hasDerivAt 1 hx)
  rw [energy_one, one_smul, Function.comp_apply, one_smul] at he
  exact he

theorem combine_deriv (hc : G.IsConformal (fun _ => Δ)) (a : ι → Word) (c : ι → ℝ) :
    HasDerivAt (fun t => combine a c (orbit G Δ t)) (combine a c (Word.D G Δ)) 1 :=
  HasDerivAt.fun_sum fun i _ => (orbit_deriv hc (a i)).fun_const_smul (c i)

theorem dilation_nonneg (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (a : ι → Word) (c : ι → ℝ) :
    0 ≤ ⟪combine a c (vector G Δ), combine a c (Word.D G Δ)⟫_ℝ := by
  let v := combine a c (vector G Δ)
  have hd := (hasDerivAt_const (1:ℝ) v).inner ℝ (combine_deriv hc a c)
  rw [inner_zero_left, add_zero] at hd
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
  have ht : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds one_pos)
  filter_upwards [ht, self_mem_nhdsWithin] with t ht ht'
  have hlt : t < 1 := ht'
  rw [slope_def_field, orbit_one]
  apply div_nonneg_of_nonpos
  · apply sub_nonpos.mpr
    change _ ≤ ⟪v,v⟫_ℝ
    rw [real_inner_self_eq_norm_sq, sq]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (contraction hc hb a c ht hlt.le) (norm_nonneg _))
  exact sub_nonpos.mpr hlt.le

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
