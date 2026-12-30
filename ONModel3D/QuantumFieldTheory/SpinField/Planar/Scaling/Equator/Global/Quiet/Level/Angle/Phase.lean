module

public import UniqueCFT.Conformal.Modular.Bisognano.Frequency
import all UniqueCFT.Conformal.Modular.Bisognano.BoostPhase
import Mathlib.Tactic.FinCases

/-! The boost phase at Euclidean points. The time of every point is imaginary,
so a boost by an imaginary angle is a rotation of the points in the plane
of the time axis and the first axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.GNS (flatPoint rightWedge tailMomentum)
open UniqueCFT.Modular.Bisognano
open scoped ContDiff Topology

/-- A phase with complex units on the position coordinates. -/
def twist {m : ℕ} (P : Phase m) (c : Fin m → ℂ) (hc : ∀ i, c i ≠ 0) : Phase m where
  angle z p x := ∑ i, c i * P.angle z p (Pi.single i 1) * (x i : ℂ)
  smooth := by
    refine ContDiff.sum fun i _ => ?_
    have h : ContDiff ℝ ∞ fun q : ℂ × (Fin m → ℝ) × (Fin m → ℝ) =>
        P.angle q.1 q.2.1 (Pi.single i 1) :=
      P.smooth.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const))
    have hy : ContDiff ℝ ∞ fun q : ℂ × (Fin m → ℝ) × (Fin m → ℝ) => q.2.2 i := by fun_prop
    have hx : ContDiff ℝ ∞ fun q : ℂ × (Fin m → ℝ) × (Fin m → ℝ) => ((q.2.2 i : ℝ) : ℂ) :=
      ofRealCLM.contDiff.comp hy
    exact (contDiff_const.mul h).mul hx
  entire p x := Differentiable.fun_sum fun i _ => ((P.entire p _).const_mul _).mul_const _
  position z p := by
    refine BoostBlock.linear_form _ (fun x y => ?_) (fun r x => ?_)
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,ofReal_add]; ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply,smul_eq_mul,ofReal_mul]; ring
  momentum z x := by
    choose L hL using fun i => P.momentum z (Pi.single i 1)
    refine BoostBlock.linear_form _ (fun p q => ?_) (fun r p => ?_)
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hL,hL,hL,map_add]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hL,hL,map_smul,real_smul]
      ring
  inverse i := by
    obtain ⟨B,hB,h⟩ := P.inverse i
    refine ⟨fun j z => B j z / c j,fun j => (hB j).div_const _,fun z p => (h z p).trans ?_⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk,ofReal_zero,mul_zero])
      (fun hj => (hj (Finset.mem_univ j)).elim),Pi.single_eq_same,ofReal_one,mul_one]
    field_simp [hc j]

variable {n : ℕ}

/-- The imaginary unit on every time coordinate. -/
def clockUnit (k : Fin (n * (2 + 1))) : ℂ := if (finProdFinEquiv.symm k).2 = 0 then I else 1

def euclid (n : ℕ) : Phase (n * (2 + 1)) :=
  twist (boostPhase n) clockUnit fun k => by unfold clockUnit; split_ifs <;> simp

/-- The boosted Euclidean point. -/
def lifted (z : ℂ) (y : Point 2) : Fin 3 → ℂ :=
  ![cosh z * (I * y 0) + sinh z * y 1,sinh z * (I * y 0) + cosh z * y 1,y 2]

theorem euclid_angle (z : ℂ) (p x : Fin (n * (2 + 1)) → ℝ) :
    (euclid n).angle z p x = I * ∑ i, ∑ j, (flatPoint p i j : ℂ) * lifted z (flatPoint x i) j := by
  change ∑ k, clockUnit k * BoostBlock.angle z p (Pi.single k 1) * (x k : ℂ) = _
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  have h (j : Fin 3) : clockUnit (finProdFinEquiv (i,j)) = if j = 0 then I else 1 := by
    rw [clockUnit,Equiv.symm_apply_apply]
  have ha (j : Fin 3) := BoostBlock.angle_basis z p i j
  change ∀ j : Fin 3, BoostBlock.angle z p (Pi.single (finProdFinEquiv (i,j)) 1) = _ at ha
  rw [h,h,h,ha,ha,ha]
  change _ = I * ((p (finProdFinEquiv (i,0)) : ℂ) * (cosh z * (I * x (finProdFinEquiv (i,0))) +
      sinh z * x (finProdFinEquiv (i,1))) + (p (finProdFinEquiv (i,1)) : ℂ) *
      (sinh z * (I * x (finProdFinEquiv (i,0))) + cosh z * x (finProdFinEquiv (i,1))) +
      (p (finProdFinEquiv (i,2)) : ℂ) * x (finProdFinEquiv (i,2)))
  simp [BoostBlock.coord]
  ring

/-- The Euclidean time of a point after a rotation by the angle. -/
def height (θ : ℝ) (y : Point 2) : ℝ := y 0 * Real.cos θ + y 1 * Real.sin θ

theorem lifted_im (z : ℂ) (y : Point 2) (j : Fin 3) :
    (lifted z y j).im = normal z.re ![0,height z.im y,0] j := by
  have hc : (cosh z).re = Real.cosh z.re * Real.cos z.im := by
    conv_lhs => rw [← re_add_im z,cosh_add,cosh_mul_I,sinh_mul_I]
    simp [← ofReal_cosh,← ofReal_sinh,← ofReal_cos,← ofReal_sin]
  have hc' : (cosh z).im = Real.sinh z.re * Real.sin z.im := by
    conv_lhs => rw [← re_add_im z,cosh_add,cosh_mul_I,sinh_mul_I]
    simp [← ofReal_cosh,← ofReal_sinh,← ofReal_cos,← ofReal_sin]
  have hs : (sinh z).re = Real.sinh z.re * Real.cos z.im := by
    conv_lhs => rw [← re_add_im z,sinh_add,cosh_mul_I,sinh_mul_I]
    simp [← ofReal_cosh,← ofReal_sinh,← ofReal_cos,← ofReal_sin]
  have hs' : (sinh z).im = Real.cosh z.re * Real.sin z.im := by
    conv_lhs => rw [← re_add_im z,sinh_add,cosh_mul_I,sinh_mul_I]
    simp [← ofReal_cosh,← ofReal_sinh,← ofReal_cos,← ofReal_sin]
  fin_cases j <;> simp [lifted,normal,height,hc,hc',hs,hs'] <;> ring

/-- At ordered nonnegative heights the phase decays on the spectral cone. -/
theorem euclid_sign {z : ℂ} {p x : Fin (n * (2 + 1)) → ℝ} (hp : p ∈ spectral n)
    (h0 : ∀ i, 0 ≤ height z.im (flatPoint x i))
    (hm : ∀ i j, i < j → height z.im (flatPoint x i) ≤ height z.im (flatPoint x j)) :
    ((euclid n).angle z p x).re ≤ 0 := by
  let τ (i : Fin n) := height z.im (flatPoint x i)
  let S (a : Fin n → ℝ) : ℝ := ∑ i, ∑ j, normal z.re ![0,a i,0] j * flatPoint p i j
  have hr : ((euclid n).angle z p x).re = -S τ := by
    rw [euclid_angle,I_mul_re]
    simp only [im_sum,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,lifted_im,S,τ]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _)
  rw [hr]
  have hlin (ε : ℝ) : S (fun i => τ i + ε*((i:ℝ)+1)) = S τ + ε * S (fun i => (i:ℝ)+1) := by
    simp only [S,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    fin_cases j <;> simp [normal] <;> ring
  have hpos (ε : ℝ) (hε : 0 < ε) : 0 ≤ S τ + ε * S (fun i => (i:ℝ)+1) := by
    rw [← hlin]
    have hf : (fun i => normal z.re ![0,τ i + ε*((i:ℝ)+1),0]) ∈ ForwardConeAbs 2 n := by
      intro i
      dsimp only
      split
      · rename_i hi
        have hw : rightWedge ![0,τ i + ε*((i:ℝ)+1),0] := by
          change |(0:ℝ)| < τ i + ε*((i:ℝ)+1)
          rw [abs_zero]
          exact add_pos_of_nonneg_of_pos (h0 i) (by positivity)
        simpa only [Pi.zero_apply,sub_zero] using normal_forward z.re hw
      · rename_i hi
        let j : Fin n := ⟨i.val-1,by omega⟩
        have hji : j < i := by change i.val-1 < i.val; omega
        have hc : ((j:ℕ):ℝ) + 1 = (i:ℕ) := by
          change ((i.val-1:ℕ):ℝ) + 1 = (i.val:ℝ)
          rw [Nat.cast_sub (by omega)]
          ring
        have hw : rightWedge (![0,τ i + ε*((i:ℝ)+1),0] - ![0,τ j + ε*((j:ℝ)+1),0]) := by
          change |(0:ℝ)-0| < (τ i + ε*((i:ℝ)+1)) - (τ j + ε*((j:ℝ)+1))
          rw [sub_zero,abs_zero,hc]
          have := hm j i hji
          change τ j ≤ τ i at this
          linarith only [this,hε]
        have hn := normal_forward z.re hw
        rw [normal_sub] at hn
        exact hn
    have hd := hp _ ⟨_,hf,rfl⟩
    rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type] at hd
    simp only [flattenCLEquivReal_apply,Equiv.symm_apply_apply] at hd
    exact hd
  refine neg_nonpos.mpr (le_of_forall_pos_le_add fun ε hε => ?_)
  by_cases hB : S (fun i => (i:ℝ)+1) ≤ 0
  · have := hpos 1 one_pos
    have h2 := hpos ε hε
    nlinarith only [h2,mul_nonpos_of_nonneg_of_nonpos hε.le hB,hε]
  · rw [not_le] at hB
    have h2 := hpos (ε / S (fun i => (i:ℝ)+1)) (div_pos hε hB)
    rwa [div_mul_cancel₀ _ hB.ne'] at h2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
