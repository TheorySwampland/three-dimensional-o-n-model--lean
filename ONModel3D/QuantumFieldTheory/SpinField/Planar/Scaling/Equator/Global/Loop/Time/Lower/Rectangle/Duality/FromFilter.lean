module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Filter
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform filter cancellation gives an interpolant with a prescribed growth budget. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Finset Filter MeasureTheory Set Real
open UniqueCFT.Entropy
open Light.Plane (step Whole)
open Light.Frequency (displacedSample)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

private theorem sparse_interpolant {n H N : ℕ} (hn : 0 < n) (hH : 0 < H) (hN : 0 < N)
    {h ε C : ℝ} (hsize : 2*h*(N : ℝ) ≤ (H : ℝ)*n) (hC : 0 ≤ C)
    {f : ℤ → ℂ} (hf : ∀ j : ℤ, ‖f j‖ ≤ C)
    (hgrowth : Real.exp (900*(n : ℝ))*C ≤ Real.exp ((ε*h)*(N : ℝ)))
    (hres : ∀ j : ℤ, j.natAbs ≤ 100*(H*n) →
      ‖residual n H j f‖ ≤ Real.exp (-(2*h)*(N : ℝ))) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Crossing.box (-h) h h) ∧
      (∀ z ∈ Crossing.box (-h) h h, ‖g z‖ ≤ Real.exp ((ε*h)*(N : ℝ))) ∧
      ∀ j : ℤ, j ≠ 0 → (j.natAbs : ℝ) ≤ h*(N : ℝ) →
        ‖g ((j : ℂ)/N) - f j‖ ≤ Real.exp (-(2*h)*(N : ℝ)) := by
  let scale (z : ℂ) := (N : ℂ)*z/(H : ℂ)
  let g (z : ℂ) := ∑ j ∈ range (100*n+1), coeff n (scale z) j * f (H*j : ℕ)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hscale : Differentiable ℂ scale :=
    ((differentiable_const (N : ℂ)).mul differentiable_id).div_const _
  have hdiff : Differentiable ℂ g := by
    apply Differentiable.fun_sum
    intro j _
    unfold coeff
    exact ((Polynomial.differentiable _).comp hscale).mul_const _
  refine ⟨g,hdiff.differentiableOn,?_,?_⟩
  · intro z hz
    have hbox : ‖z‖ ≤ 2*h := (Complex.norm_le_abs_re_add_abs_im z).trans
      (by linarith only [abs_le.mpr ⟨hz.1,hz.2.1⟩,hz.2.2])
    have hdist : ‖scale z‖ ≤ 100*(n : ℝ) := by
      rw [show scale z = (N : ℂ)*z/(H : ℂ) from rfl,norm_div,norm_mul,
        Complex.norm_natCast,Complex.norm_natCast,div_le_iff₀ hH']
      calc
        _ ≤ (N : ℝ)*(2*h) := mul_le_mul_of_nonneg_left hbox (Nat.cast_nonneg _)
        _ ≤ (H : ℝ)*n := by simpa only [mul_comm (N : ℝ)] using hsize
        _ ≤ _ := by nlinarith only [mul_nonneg hH'.le (Nat.cast_nonneg n)]
    calc
      ‖g z‖ ≤ ∑ j ∈ range (100*n+1), ‖coeff n (scale z) j * f (H*j : ℕ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ range (100*n+1), ‖coeff n (scale z) j‖*C := by
        exact sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
      _ ≤ Real.exp (900*(n : ℝ))*C := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (coefficient_sum hn hdist) hC
      _ ≤ _ := hgrowth
  · intro j _ hj
    have hj' : j.natAbs ≤ 100*(H*n) := by
      have hM₀ : 0 ≤ (H : ℝ)*n := mul_nonneg hH'.le (Nat.cast_nonneg _)
      have h' : (j.natAbs : ℝ) ≤ ((100*(H*n) : ℕ) : ℝ) := by
        push_cast
        linarith only [hj,hsize,hM₀]
      exact_mod_cast h'
    have hscale' : scale ((j : ℂ)/N) = (j : ℂ)/H := by
      dsimp only [scale]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hN']
    simpa only [g,hscale',residual_apply] using hres j hj'

private theorem sample_bound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {K : ℝ} (hK : 0 ≤ K)
    {T S : Whole ν →L[ℂ] Whole ν} (hT : ‖T‖ ≤ K) (hS : ‖S‖ ≤ K)
    {x y : Whole ν} (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) (L : ℕ) (j : ℤ) :
    ‖displacedSample (step hν) T S x y L j‖ ≤ K^4 := by
  let A := step hν
  have hmul {R Q : Whole ν →L[ℂ] Whole ν} {r q : ℝ}
      (hr : ‖R‖ ≤ r) (hq : ‖Q‖ ≤ q) : ‖R*Q‖ ≤ r*q := by
    change ‖R.comp Q‖ ≤ r*q
    exact (R.opNorm_comp_le Q).trans
      (mul_le_mul hr hq (norm_nonneg Q) ((norm_nonneg R).trans hr))
  have hp (n : ℕ) : ‖A^n‖ ≤ 1 := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ]
      simpa only [one_mul] using hmul ih (Light.Plane.step_norm hν)
  have hread {T S : Whole ν →L[ℂ] Whole ν} (hT : ‖T‖ ≤ K) (hS : ‖S‖ ≤ K)
      (a b c : ℕ) : ‖inner ℂ x ((A^a*T*A^b*S*A^c) y)‖ ≤ K^4 := by
    have hop : ‖A^a*T*A^b*S*A^c‖ ≤ K*K := by
      simpa only [one_mul,mul_one] using hmul (hmul (hmul (hmul (hp a) hT) (hp b)) hS) (hp c)
    have hact : ‖(A^a*T*A^b*S*A^c) y‖ ≤ K*K*K :=
      ((A^a*T*A^b*S*A^c).le_opNorm y).trans
        (mul_le_mul hop hy (norm_nonneg _) (mul_nonneg hK hK))
    calc
      _ ≤ ‖x‖*‖(A^a*T*A^b*S*A^c) y‖ := norm_inner_le_norm _ _
      _ ≤ K*(K*K*K) := mul_le_mul hx hact (norm_nonneg _) hK
      _ = _ := by ring
  by_cases h : 0 ≤ j
  · simpa only [displacedSample,ite_eq_left h,A] using hread hT hS (L-j.natAbs) j.natAbs L
  · simpa only [displacedSample,ite_eq_right h,A] using hread hS hT L j.natAbs (L-j.natAbs)

/-- At a sufficiently large fixed stride the interpolation cost fits any
positive exponential budget, while cancellation controls the signed grid. -/
theorem FilterEstimate.sparse {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} (hfilter : FilterEstimate hν) : SparseEstimate hν := by
  intro a b δ hδ ε hε
  obtain ⟨H,hH⟩ := exists_nat_gt (max 4 (14400/ε : ℝ))
  have hH₄ : 4 ≤ H := by
    have : (4 : ℝ) ≤ H := (le_max_left _ _).trans hH.le
    exact_mod_cast this
  have hHp : 0 < H := by omega
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hHp
  have hbudget : 900 ≤ (ε/16)*(H : ℝ) := by
    have hl := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hH)
    linarith only [show 14400 < ε*(H : ℝ) by simpa only [mul_comm ε] using hl]
  obtain ⟨s,hs,he⟩ := hfilter a b δ hδ H hHp
  obtain ⟨κ,hκest,hκ⟩ := (he.and (Ioo_mem_nhdsGT (show 0 < (1 : ℝ) by norm_num))).exists
  let h := κ/8
  have hh : 0 < h := div_pos hκ.1 (by norm_num)
  have hh' : h ≤ 1/8 := div_le_div_of_nonneg_right hκ.2.le (by norm_num)
  refine ⟨s,h,hs,hh,hh',fun K hK => ?_⟩
  have hArg : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have he₁ := (tendsto_exp_atTop.comp (hArg.const_mul_atTop hh)).eventually_ge_atTop (K^4)
  have hSlope : 0 < ε*h/2 := by positivity
  have he₂ := (tendsto_exp_atTop.comp (hArg.const_mul_atTop hSlope)).eventually_ge_atTop (K^4)
  filter_upwards [hκest K hK,eventually_ge_atTop (2 : ℝ),
    (hArg.const_mul_atTop hκ.1).eventually_ge_atTop (2*(H : ℝ)),he₁,he₂]
    with r hr hr₂ hrH hK₁ hK₂ B E hB hE T S hT hS x y hx hy
  change K^4 ≤ exp (h*r) at hK₁
  change K^4 ≤ exp ((ε*h/2)*r) at hK₂
  have hr₀ : 0 ≤ r := by linarith only [hr₂]
  let n := ⌊κ*r/(H : ℝ)⌋₊
  let M := H*n
  let N := ⌊r⌋₊+1
  let L := s*N
  have hMC : (M : ℝ) = (H : ℝ)*n := Nat.cast_mul H n
  have hN : 0 < N := by dsimp only [N]; omega
  have hN₁ : r ≤ (N : ℝ) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one r).le
  have hN₂ : (N : ℝ) ≤ r+1 := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using
      add_le_add (Nat.floor_le hr₀) (le_refl (1 : ℝ))
  have hM₁ : κ*r/2 ≤ (M : ℝ) := by
    have hn' : κ*r < ((n : ℝ)+1)*(H : ℝ) :=
      (div_lt_iff₀ hHr).mp (Nat.lt_floor_add_one (κ*r/(H : ℝ)))
    rw [hMC]
    linarith only [show κ*r < (H : ℝ)*n+(H : ℝ) by linarith only [hn'],hrH]
  have hM₂ : (M : ℝ) ≤ κ*r := by
    have hn' : (n : ℝ) ≤ κ*r/(H : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg hκ.1.le hr₀) hHr.le)
    rw [hMC,mul_comm (H : ℝ)]
    exact (le_div_iff₀ hHr).mp hn'
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    rw [hMC,hn,Nat.cast_zero,mul_zero] at hM₁
    have hκr := mul_pos hκ.1 (show 0 < r by linarith only [hr₂])
    linarith only [hM₁,hκr]
  have hL : ⌊r*(s : ℝ)⌋₊ ≤ L := by
    have h' : (⌊r*(s : ℝ)⌋₊ : ℝ) ≤ (L : ℝ) := by
      rw [show (L : ℝ) = (N : ℝ)*s by simp only [L,Nat.cast_mul,mul_comm]]
      exact (Nat.floor_le (mul_nonneg hr₀ (Nat.cast_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hN₁ (Nat.cast_nonneg _))
    exact_mod_cast h'
  have hreserve : 2*h*(N : ℝ)+h*r ≤ (M : ℝ) := by
    calc
      _ ≤ 2*h*(r+1)+h*r := add_le_add
        (mul_le_mul_of_nonneg_left hN₂ (by positivity)) le_rfl
      _ ≤ 4*h*r := by linarith only [mul_le_mul_of_nonneg_left hr₂ hh.le]
      _ = κ*r/2 := by dsimp only [h]; ring
      _ ≤ _ := hM₁
  have hsize : 2*h*(N : ℝ) ≤ (H : ℝ)*n := by
    rw [← hMC]
    linarith only [hreserve,mul_nonneg hh.le hr₀]
  have hdeg : 900*(n : ℝ) ≤ (ε*h/2)*r := by
    calc
      _ ≤ (ε/16)*(M : ℝ) := by
        rw [hMC]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg n)
      _ ≤ (ε/16)*(κ*r) := mul_le_mul_of_nonneg_left hM₂ (by positivity)
      _ = _ := by dsimp only [h]; ring
  have hgrowth : exp (900*(n : ℝ))*K^4 ≤ exp ((ε*h)*(N : ℝ)) := by
    refine (mul_le_mul (exp_le_exp.mpr hdeg) hK₂ (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hN₁ (mul_pos hε hh).le])
  let f := displacedSample (step hν) T S x y L
  have hf : ∀ j : ℤ, ‖f j‖ ≤ K^4 :=
    sample_bound hν hK.le (hT.bound hν) (hS.bound hν) hx hy L
  have hres (j : ℤ) (hj : j.natAbs ≤ 100*(H*n)) :
      ‖residual n H j f‖ ≤ exp (-(2*h)*(N : ℝ)) := by
    calc
      _ ≤ ‖x‖*(K*K*exp (-(M : ℝ))*‖y‖) :=
        hr M L hM₁ hM₂ hL B E hB hE T S hT hS _ (residual_cancellation hn hH₄ hj) x y
      _ ≤ K*(K*K*exp (-(M : ℝ))*K) := mul_le_mul hx
        (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity) hK.le
      _ = K^4*exp (-(M : ℝ)) := by ring
      _ ≤ exp (h*r)*exp (-(M : ℝ)) := mul_le_mul_of_nonneg_right hK₁ (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith only [hreserve])
  exact sparse_interpolant hn hHp hN hsize (by positivity) hf hgrowth hres

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
