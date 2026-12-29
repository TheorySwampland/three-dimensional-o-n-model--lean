module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Grid
public import Mathlib.LinearAlgebra.Lagrange
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Polynomial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Rate
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stable interpolation of analytic slab samples from nonnegative nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Finset Metric Polynomial Light.Slab

/-- Lagrange coefficients for the integer nodes from zero through `100*m`. -/
def coeff (m : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  (Lagrange.basis (range (100*m+1)) (fun i : ℕ => (i : ℂ)) j).eval z

theorem coefficient_sum {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ ≤ 100*(m : ℝ)) :
    ∑ j ∈ range (100*m+1), ‖coeff m z j‖ ≤ Real.exp (900*(m : ℝ)) := by
  have hz' : ‖z‖ ≤ ‖(1 : ℂ)‖ * (100*m : ℕ) := by simpa using hz
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    ∑ j ∈ range (100*m+1), ‖coeff m z j‖ ≤
        ∑ _j ∈ range (100*m+1), Real.exp (4*(100*m : ℕ)) := by
      apply sum_le_sum
      intro j hj
      simpa only [coeff,one_mul] using
        Crossing.basis_disk_bound (Nat.le_of_lt_succ (mem_range.mp hj)) one_ne_zero hz'
    _ = ((100*m : ℕ) + 1 : ℝ) * Real.exp (4*(100*m : ℕ)) := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ Real.exp (900*(m : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hm']

private theorem polynomial_eq {m : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ 100*m) (z : ℂ) :
    P.eval z = ∑ j ∈ range (100*m+1), coeff m z j * P.eval (j : ℂ) := by
  let v : ℕ → ℂ := fun i => i
  have hv : Set.InjOn v (range (100*m+1)) := Nat.cast_injective.injOn
  have hdeg : P.degree < ((range (100*m+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  have he := congrArg (eval z) (Lagrange.eq_interpolate hv hdeg)
  rw [Lagrange.interpolate_apply] at he
  change evalRingHom z P = evalRingHom z
    (∑ j ∈ range (100*m+1), C (P.eval (v j)) * Lagrange.basis (range (100*m+1)) v j) at he
  rw [map_sum] at he
  simp only [coe_evalRingHom,eval_mul,eval_C] at he
  rw [he]
  apply sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

private theorem two_le_exp {m : ℕ} (hm : 0 < m) : 2 ≤ Real.exp (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hm',Real.add_one_le_exp (m : ℝ)]

private theorem chart {m H : ℕ} (hm : 0 < m) (hH : 1 ≤ H) {f : ℤ → ℂ}
    (hf : Samples (100*H*m) (Real.exp ((H : ℝ)*m)) (Real.exp (-(4000*(H : ℝ)))) f) :
    ∃ g : ℂ → ℂ, (∀ j : ℤ, j.natAbs ≤ 100*H*m → f j = g j) ∧
      ∀ z : ℂ, ‖z‖ ≤ 100*(m : ℝ) →
        ‖g ((H : ℂ)*z)‖ ≤ Real.exp ((H : ℝ)*m) ∧
        ‖(∑ j ∈ range (100*m+1), coeff m z j * f (H*j : ℕ)) - g ((H : ℂ)*z)‖ ≤
          Real.exp (-300000*(H : ℝ)*(m : ℝ)) := by
  obtain ⟨R,g,hR,hr,hg,hb,hf⟩ := hf
  let q := Real.exp (-(4000*(H : ℝ)))
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH₀ : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hmr : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hprod : (m : ℝ) ≤ (H : ℝ)*m := le_mul_of_one_le_left hmr hH'
  have htwo := (two_le_exp hm).trans (Real.exp_le_exp.mpr hprod)
  have hq : q ≤ 1/2 :=
    (Real.exp_le_exp.mpr (show -(4000*(H : ℝ)) ≤ -4000 by linarith only [hH'])).trans fraction_le
  obtain ⟨Q,hQ,herr⟩ := Light.Frequency.analytic_polynomial hR hg hb (Real.exp_pos _).le hq (100*m)
  let P := Q.comp (C (H : ℂ)*X)
  have hP : P.natDegree ≤ 100*m := by
    refine natDegree_comp_le.trans ?_
    simpa only [natDegree_C_mul_X _ hH₀,mul_one] using hQ
  have hPeval (z : ℂ) : P.eval z = Q.eval ((H : ℂ)*z) := by
    simp only [P,eval_comp,eval_mul,eval_C,eval_X]
  have htail :
      2 * Real.exp ((H : ℝ)*m) * q^(100*m+1) ≤ Real.exp (-399000*(H : ℝ)*(m : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le) (by positivity)).trans ?_
    dsimp only [q]
    rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [hH',hprod,hmr]
  have hregion {z : ℂ} (hz : ‖z‖ ≤ 100*(m : ℝ)) : ‖(H : ℂ)*z‖ ≤ q*R := by
    calc
      ‖(H : ℂ)*z‖ = (H : ℝ)*‖z‖ := by rw [norm_mul,Complex.norm_natCast]
      _ ≤ (H : ℝ)*(100*(m : ℝ)) := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
      _ = ((100*H*m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q*R := hr
  have herror {z : ℂ} (hz : ‖z‖ ≤ 100*(m : ℝ)) :
      ‖g ((H : ℂ)*z) - P.eval z‖ ≤ Real.exp (-399000*(H : ℝ)*(m : ℝ)) := by
    rw [hPeval]
    exact (herr _ (hregion hz)).trans htail
  refine ⟨g,hf,fun z hz => ⟨?_,?_⟩⟩
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg
      (fun w hw => hb w (frontier_ball_subset_sphere hw)) (subset_closure ?_)
    rw [mem_ball,dist_zero_right]
    exact (hregion hz).trans_lt
      ((mul_le_mul_of_nonneg_right hq hR.le).trans_lt (by linarith only [hR]))
  have he (j : ℕ) (hj : j ∈ range (100*m+1)) :
      ‖f (H*j : ℕ) - P.eval (j : ℂ)‖ ≤ Real.exp (-399000*(H : ℝ)*(m : ℝ)) := by
    have hj' : j ≤ 100*m := Nat.le_of_lt_succ (mem_range.mp hj)
    have hj'' : ((H*j : ℕ) : ℤ).natAbs ≤ 100*H*m := by
      simpa only [Int.natAbs_natCast,mul_comm 100 H,mul_assoc] using Nat.mul_le_mul_left H hj'
    rw [hf _ hj'',Int.cast_natCast,Nat.cast_mul]
    apply herror
    rw [Complex.norm_natCast]
    exact_mod_cast hj'
  let E := Real.exp (-399000*(H : ℝ)*(m : ℝ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hsum :
      ‖(∑ j ∈ range (100*m+1), coeff m z j * f (H*j : ℕ)) - P.eval z‖ ≤
        Real.exp (900*(m : ℝ))*E := by
    rw [polynomial_eq hP z, ← sum_sub_distrib]
    simp only [← mul_sub]
    calc
      _ ≤ ∑ j ∈ range (100*m+1), ‖coeff m z j * (f (H*j : ℕ) - P.eval (j : ℂ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ range (100*m+1), ‖coeff m z j‖*E := by
        exact sum_le_sum fun j hj => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (he j hj) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (coefficient_sum hm hz) hE
  have hbound : Real.exp (900*(m : ℝ))*E ≤ Real.exp (-398000*(H : ℝ)*(m : ℝ)) := by
    dsimp only [E]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hprod])
  have hE' : E ≤ Real.exp (-398000*(H : ℝ)*(m : ℝ)) :=
    (le_mul_of_one_le_left hE (Real.one_le_exp (by positivity))).trans hbound
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.eval z) _).trans
    ((add_le_add (hsum.trans hbound) ((norm_sub_rev _ _).trans_le ((herror hz).trans hE'))).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith only [hprod,hmr])

/-- The signed sample lies in the normalized interpolation disk. -/
theorem normalized_norm {m H : ℕ} (hH : 1 ≤ H) {j₀ : ℤ} (hj : j₀.natAbs ≤ 100*H*m) :
    ‖(j₀ : ℂ)/H‖ ≤ 100*(m : ℝ) := by
  have hH₀ : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hH₀,Complex.norm_intCast,
    ← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]
  have hj' : (j₀.natAbs : ℝ) ≤ ((100*H*m : ℕ) : ℝ) := by exact_mod_cast hj
  convert hj' using 1
  push_cast
  ring

/-- A row sampled every `H` lattice steps reconstructs the full signed interval. -/
theorem sample_error_scaled {m H : ℕ} (hm : 0 < m) (hH : 1 ≤ H) {j₀ : ℤ}
    (hj : j₀.natAbs ≤ 100*H*m) {f : ℤ → ℂ}
    (hf : Samples (100*H*m) (Real.exp ((H : ℝ)*m)) (Real.exp (-(4000*(H : ℝ)))) f) :
    ‖f j₀ - ∑ j ∈ range (100*m+1), coeff m ((j₀ : ℂ)/H) j * f (H*j : ℕ)‖ ≤
      Real.exp (-300000*(H : ℝ)*(m : ℝ)) := by
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  obtain ⟨g,hg,ha⟩ := chart hm hH hf
  have he : (H : ℂ)*((j₀ : ℂ)/H) = j₀ := by
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hHc]
  have hs := (ha _ (normalized_norm hH hj)).2
  rw [he,← hg _ hj,norm_sub_rev] at hs
  exact hs

theorem sample_error_stride {m H : ℕ} (hm : 0 < m) (hH : 1 ≤ H) {j₀ : ℤ}
    (hj : j₀.natAbs ≤ 100*H*m) {f : ℤ → ℂ}
    (hf : Samples (100*H*m) (Real.exp m) (Real.exp (-(4000*(H : ℝ)))) f) :
    ‖f j₀ - ∑ j ∈ range (100*m+1), coeff m ((j₀ : ℂ)/H) j * f (H*j : ℕ)‖ ≤
      Real.exp (-300000*(H : ℝ)*(m : ℝ)) := by
  obtain ⟨R,g,hR,hr,hg,hb,hf⟩ := hf
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hprod : (m : ℝ) ≤ (H : ℝ)*m := le_mul_of_one_le_left (Nat.cast_nonneg m) hH'
  exact sample_error_scaled hm hH hj
    ⟨R,g,hR,hr,hg,fun z hz => (hb z hz).trans (Real.exp_le_exp.mpr hprod),hf⟩

theorem sample_error {m : ℕ} (hm : 0 < m) {j₀ : ℤ} (hj : j₀.natAbs ≤ 100*m)
    {f : ℤ → ℂ} (hf : Samples (100*m) (Real.exp m) (Real.exp (-4000)) f) :
    ‖(∑ j ∈ range (100*m+1), coeff m (j₀ : ℂ) j * f j) - f j₀‖ ≤
      Real.exp (-300000*(m : ℝ)) := by
  rw [norm_sub_rev]
  simpa only [mul_one,Nat.cast_one,div_one,one_mul] using
    (sample_error_stride hm (show 1 ≤ 1 from le_rfl) (f := f)
      (by simpa only [mul_one] using hj) (by simpa using hf))

theorem sample_sum {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ ≤ 100*(m : ℝ))
    {f : ℤ → ℂ} (hf : Samples (100*m) (Real.exp m) (Real.exp (-4000)) f) :
    ‖∑ j ∈ range (100*m+1), coeff m z j * f j‖ ≤ 2*Real.exp m := by
  obtain ⟨g,_,ha⟩ := chart hm (show 1 ≤ 1 from le_rfl) (f := f) (by simpa using hf)
  have hb : ‖g z‖ ≤ Real.exp m := by simpa only [Nat.cast_one,one_mul] using (ha z hz).1
  have he : ‖(∑ j ∈ range (100*m+1), coeff m z j * f j) - g z‖ ≤
      Real.exp (-300000*(m : ℝ)) := by
    simpa only [Nat.cast_one,mul_one,one_mul] using (ha z hz).2
  have h_exp : Real.exp (-300000*(m : ℝ)) ≤ Real.exp m := by
    have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    exact Real.exp_le_exp.mpr (by linarith only [hm'])
  have hn := norm_sub_norm_le (∑ j ∈ range (100*m+1), coeff m z j * f j) (g z)
  linarith only [hn,he,hb,h_exp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
